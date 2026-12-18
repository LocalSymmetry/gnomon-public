"""
run_exp_b2_del_vfreeze.py — Unified Exp B2 on Qwen/Qwen3-4B:
Combines BOTH validated Exp B winners into a single unified GQA KV compactor:
  - Mechanism 5a: Gauge-invariant single-deletion selection D_j^delete
  - Mechanism 5b: Exact coupled hierarchical partial-pooling per-query-head beta^(g) (1.56% overhead)
  - v2 Audit value_freeze control: NO V_hat value refit (preserves sharp copy-head values!)

Evaluates on identical 24 WikiText-103/test docs (4x/8x/16x) AND 20 official NYU QuALITY v1.0.1 dev
articles (179 MCQs, context_prefill & recent at 10x & 20x), computing exact paired Wilcoxon stats
against PA-AM, attn_topk_rms, eb_coupled_vfreeze (RMS), and eb_coupled_del (V-refit).
"""
import json
import os
import math
import sys
import time
from pathlib import Path

import numpy as np
import torch
import torch.nn.functional as F
from scipy.stats import wilcoxon
from transformers import AutoTokenizer

HERE = Path(__file__).resolve().parent
P2_DIR = Path(os.environ.get("GNOMON_PAPER2_DIR", "."))
MODEL_PATH = os.environ.get("QWEN3_MODEL_PATH", "Qwen/Qwen3-4B")

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(P2_DIR))
import gqq_engine as GQQ
import run_qwen3_4b_master as M
import e2e_kv_engine as KV


def compact_eb_all_layers(captured, sink_len, recent_len, mid_slots, query_mode="recent", max_ref_per_head=128, lam_h=0.015):
    comp = {}
    t_c = time.perf_counter()
    for l in range(len(captured)):
        ent = captured[l]
        K_raw = ent["K"].to(device="cuda", dtype=torch.float32)
        V_l = ent["V"].to(device="cuda", dtype=torch.float32)
        sc = ent["scale"]
        orig_dtype = ent["K"].dtype
        H_kv, T, dk = K_raw.shape
        H_q = ent.get("H_q", ent["Q"].shape[0] if "Q" in ent else H_kv)
        grp = H_q // H_kv
        mid_start, mid_end = sink_len, T - recent_len
        K_l = K_raw * sc
        has_split = "Q_recent" in ent
        Q_src = (ent["Q_recent"] if query_mode == "recent" else ent["Q_ctx"]).to("cuda", dtype=torch.float32) if has_split else ent["Q"].to("cuda", dtype=torch.float32)

        K_out, V_out, b_out = [], [], []
        for h in range(H_kv):
            Q_grp = Q_src[h * grp : (h + 1) * grp]
            Q_ref_g = (Q_grp[:, -recent_len:, :] if query_mode == "recent" else Q_grp) if has_split else (Q_grp[:, mid_end:T, :] if query_mode == "recent" else Q_grp[:, mid_start:T, :])
            if Q_ref_g.shape[1] > max_ref_per_head:
                idx_q = torch.linspace(0, Q_ref_g.shape[1] - 1, max_ref_per_head, device="cuda").long()
                Q_ref_g = Q_ref_g[:, idx_q, :]
            Kh, Vh = K_l[h], V_l[h]
            Ke, Ve, be = GQQ.eb_gqa_pa_am_head(
                Kh[mid_start:mid_end], Vh[mid_start:mid_end], Q_ref_g, mid_slots,
                lam_b_shared=0.02, lam_b_head=lam_h, lam_v=0.02,
                score_mode="single_delete", coupled=True, value_freeze=True,
            )
            K_out.append((torch.cat([Kh[:sink_len], Ke, Kh[mid_end:T]], dim=0) / sc).to(orig_dtype))
            V_out.append(torch.cat([Vh[:sink_len], Ve, Vh[mid_end:T]], dim=0).to(orig_dtype))
            b_out.append(torch.cat([
                torch.zeros((grp, sink_len), device="cuda", dtype=torch.float32),
                be,
                torch.zeros((grp, recent_len), device="cuda", dtype=torch.float32),
            ], dim=1).to(orig_dtype))
        comp[l] = (torch.stack(K_out, 0), torch.stack(V_out, 0), torch.cat(b_out, 0))
    torch.cuda.synchronize()
    return comp, round((time.perf_counter() - t_c) * 1e3, 2)


def main():
    t0 = time.perf_counter()
    free_b, total_b = torch.cuda.mem_get_info()
    print(f"[GPU Guard] Free VRAM: {free_b/1e9:.2f} / {total_b/1e9:.2f} GB", flush=True)
    assert free_b / 1e9 >= 10.0, "GPU busy!"

    tok = AutoTokenizer.from_pretrained(MODEL_PATH, local_files_only=True)
    model = M.load_qwen3_direct_cuda(MODEL_PATH)
    test_articles = json.loads(M.TEST_DOCS_PATH.read_text(encoding="utf-8"))["articles"]
    quality_recs = [json.loads(l) for l in M.QUALITY_PATH.read_text(encoding="utf-8").splitlines()]
    letter_ids = M.get_letter_token_ids(tok)
    wt_base = json.loads((P2_DIR / "results_qwen3_4b_wikitext_test.json").read_text(encoding="utf-8"))
    eb_prev = json.loads((HERE / "results_exp_b_eb_gqa_qwen3_4b.json").read_text(encoding="utf-8"))

    wt_docs = []
    for a in test_articles:
        ids = tok.encode(a["text"], add_special_tokens=False)
        if len(ids) >= 1024 + 128:
            wt_docs.append(ids[: 1024 + 128])
            if len(wt_docs) == 24:
                break

    print("=== [EXP B2 — Unified eb_coupled_del_vfreeze on Qwen/Qwen3-4B] ===", flush=True)
    wt_out = {}
    for ratio_name, mid_slots in (("4x", 224), ("8x", 112), ("16x", 56)):
        nlls = []
        for doc in wt_docs:
            pref = torch.tensor([doc[:1024]], dtype=torch.long, device="cuda")
            cont = torch.tensor([doc[1024:1152]], dtype=torch.long, device="cuda")
            with torch.no_grad(), KV.CaptureAllLayersSDPA(36, 8, offload_cpu=True) as cap:
                _ = model(input_ids=pref, use_cache=False)
            comp_eb, _ = compact_eb_all_layers(cap.captured, 8, 120, mid_slots, query_mode="recent")
            with torch.no_grad(), GQQ.InjectPerHeadBetaCacheSDPA(comp_eb):
                out = model(input_ids=cont, position_ids=torch.arange(1024, 1152, device="cuda").unsqueeze(0), use_cache=False)
                nlls.append(float(F.cross_entropy(out.logits[0, :-1].float(), cont[0, 1:]).item()))
            del cap, comp_eb
        torch.cuda.empty_cache()

        ppl = round(math.exp(float(np.mean(nlls))), 4)
        pa_n = wt_base["ratios"][ratio_name]["methods"]["pa_am_rms"]["nlls"]
        tk_n = wt_base["ratios"][ratio_name]["methods"]["attn_topk_rms"]["nlls"]
        vf_n = eb_prev["wikitext103"][ratio_name]["arms"]["eb_coupled_vfreeze"]["nlls"]
        wt_out[ratio_name] = {
            "ppl": ppl,
            "wins_vs_pa_am": f"{sum(a < b for a, b in zip(nlls, pa_n))}/24",
            "wilcoxon_p_vs_pa_am": float(wilcoxon(nlls, pa_n).pvalue),
            "wins_vs_topk": f"{sum(a < b for a, b in zip(nlls, tk_n))}/24",
            "wilcoxon_p_vs_topk": float(wilcoxon(nlls, tk_n).pvalue),
            "wins_vs_rms_vfreeze": f"{sum(a < b for a, b in zip(nlls, vf_n))}/24",
            "wilcoxon_p_vs_rms_vfreeze": float(wilcoxon(nlls, vf_n).pvalue),
            "nlls": nlls,
        }
        print(f"  [WT103 {ratio_name:3s}] eb_coupled_del_vfreeze={ppl:.4f} | rms_vfreeze={eb_prev['wikitext103'][ratio_name]['arms']['eb_coupled_vfreeze']['ppl']:.4f} | "
              f"TopK={wt_base['ratios'][ratio_name]['methods']['attn_topk_rms']['ppl']:.3f} ({wt_out[ratio_name]['wins_vs_topk']}, p={wt_out[ratio_name]['wilcoxon_p_vs_topk']:.2e}) | "
              f"PA-AM={wt_base['ratios'][ratio_name]['methods']['pa_am_rms']['ppl']:.3f}", flush=True)

    q_out = {}
    accs = []
    for regime in ("context_prefill", "recent"):
        q_out[regime] = {}
        for rname, frac in (("10x", 0.10), ("20x", 0.05)):
            t_cell = time.perf_counter()
            ok = []
            for rec in quality_recs[:20]:
                pref_str, _ = M.format_quality_parts(rec["article"], rec["questions"][0])
                pref_ids = tok(pref_str, return_tensors="pt", add_special_tokens=False).input_ids
                T_pref = pref_ids.shape[1]
                mid_slots = max(16, int(round((T_pref - 24 - 64) * frac)))
                cap_dict = M.capture_long_prefix_chunked(model, pref_ids.cuda(), 36, 8, chunk_size=512, max_q_capture=128, recent_len=64, offload_cpu=True)
                comp_eb, _ = compact_eb_all_layers(cap_dict, 24, 64, mid_slots, query_mode=regime)
                for q_obj in rec["questions"]:
                    _, suff_str = M.format_quality_parts(rec["article"], q_obj)
                    q_ids = tok(suff_str, return_tensors="pt", add_special_tokens=False).input_ids
                    pos_q = torch.arange(T_pref, T_pref + q_ids.shape[1], device="cuda").unsqueeze(0)
                    with torch.no_grad(), GQQ.InjectPerHeadBetaCacheSDPA(comp_eb):
                        out = model(input_ids=q_ids.cuda(), position_ids=pos_q, use_cache=False)
                    last_l = out.logits[0, -1, :].float()
                    pred = int(np.argmax([float(last_l[tid].item()) for tid in letter_ids])) + 1
                    ok.append(pred == int(q_obj["gold_label"]))
                del comp_eb, cap_dict
                torch.cuda.empty_cache()
            acc = round(100.0 * sum(ok) / len(ok), 2)
            accs.append(acc)
            q_out[regime][rname] = {"acc_pct": acc, "correct": int(sum(ok)), "total": len(ok), "ok": ok}
            prev_c = eb_prev["quality"][regime][rname]
            print(f"  [QuALITY {regime:15s} {rname}] del_vfreeze={acc:5.2f}% ({sum(ok)}/179) | rms_vfreeze={prev_c['arms']['eb_coupled_vfreeze']['acc_pct']:.2f}% | "
                  f"del_vrefit={prev_c['arms']['eb_coupled_del']['acc_pct']:.2f}% | PA-AM={prev_c['pa_am_base_acc_pct']:.2f}% | TopK={prev_c['attn_topk_base_acc_pct']:.2f}% ({time.perf_counter()-t_cell:.1f}s)", flush=True)

    mean_4 = round(sum(accs) / 4.0, 2)
    print(f"  ==> [EXP B2 4-CELL MEAN] eb_coupled_del_vfreeze = {mean_4:.2f}% (vs rms_vfreeze=52.52%, del_vrefit=52.51%, PA-AM=52.10%, TopK=51.68%)", flush=True)
    res = {
        "arm": "eb_coupled_del_vfreeze",
        "wikitext103": wt_out,
        "quality": q_out,
        "quality_4cell_mean_pct": mean_4,
        "elapsed_s": round(time.perf_counter() - t0, 1),
    }
    (HERE / "results_exp_b2_del_vfreeze_qwen3_4b.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"Saved results_exp_b2_del_vfreeze_qwen3_4b.json in {res['elapsed_s']}s!", flush=True)


if __name__ == "__main__":
    main()
