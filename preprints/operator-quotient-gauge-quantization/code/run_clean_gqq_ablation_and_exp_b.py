"""
run_clean_gqq_ablation_and_exp_b.py — Single-Session Runner (ZERO repeated E: import penalty!)
Executes in ONE Python process on RTX 3060 (< 10 GB peak VRAM, < 2.5 GB host RAM):
  PART 1: Preregistered Exp B + EXT-3 (`Coupled EB-GQA` KV Compaction on Qwen/Qwen3-4B)
          -> saves `results_exp_b_eb_gqa_qwen3_4b.json` immediately upon completion!
  PART 2: Clean Single-Factor 3.000 bpw GQQ Ablation Ladder (PURE 1D PA-GPTQ, ZERO SmoothQuant
          16x weight inflation, ZERO eta_asym 6.45x down_proj blowup, ZERO noisy 2D-Kron clipping!):
            - Arm 1: `vo_orth_had_pa_gptq_3.00`  (Track 1 Stock-GGUF TIED=True, V-O H_128 only)
            - Arm 2: `vo_bal_gmd_c2_perm_l06_pa_gptq_3.00` (Track 1 TIED=True: V-O Balanced-GMD
                     cond_cap=2.0 + SwiGLU pure permutation Pi [no scale inflation!] + L06 refit)
            - Arm 3: `paley_resid_vo_had_pa_gptq_3.00` (Track 2 on Qwen3-4B / Track 1 ZERO-EXTRA-BYTES
                     preview for UNTIED Qwen3.8-27B!: Exact flat Paley H_20 x H_128 residual gauge +
                     V-O H_128 + pure 1D PA-GPTQ!)
          -> saves `results_exp_a_clean_ablations_qwen3_4b.json` incrementally after EACH arm!
"""
import gc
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
QUANT_DIR = Path(os.environ.get("GNOMON_PILOT_DIR", "."))
MODEL_PATH = os.environ.get("QWEN3_MODEL_PATH", "Qwen/Qwen3-4B")

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(P2_DIR))
sys.path.insert(0, str(QUANT_DIR))

import gqq_engine as GQQ
import run_qwen3_4b_master as M
import e2e_kv_engine as KV
import gnomon_quant_engine as QENG


def eval_wt_1024_fast(model, wt_docs):
    nlls = []
    with torch.no_grad():
        for ids in wt_docs:
            t = torch.tensor([ids[:1024]], dtype=torch.long, device="cuda")
            out = model(input_ids=t, use_cache=False)
            nlls.append(float(F.cross_entropy(out.logits[0, :-1].float(), t[0, 1:]).item()))
            del out
    return float(math.exp(float(np.mean(nlls))))


def run_part1_exp_b(model, tok, wt_docs, quality_recs, letter_ids):
    print("\n================ PART 1: EXP B + EXT-3 (Coupled EB-GQA KV Compaction) ================", flush=True)
    t0 = time.perf_counter()

    def compact_eb_all_layers(captured, sink_len, recent_len, mid_slots, query_mode="recent", score_mode="rms", value_freeze=False, max_ref_per_head=128, lam_h=0.015):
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
                    score_mode=score_mode, coupled=True, value_freeze=value_freeze,
                )
                K_out.append((torch.cat([Kh[:sink_len], Ke, Kh[mid_end:T]], dim=0) / sc).to(orig_dtype))
                V_out.append(torch.cat([Vh[:sink_len], Ve, Vh[mid_end:T]], dim=0).to(orig_dtype))
                b_out.append(torch.cat([
                    torch.zeros((grp, sink_len), device="cuda", dtype=torch.float32),
                    be,
                    torch.zeros((grp, recent_len), device="cuda", dtype=torch.float32),
                ], dim=1).to(orig_dtype))
            # Keep GPU-resident (~100 MB VRAM) to avoid 10x PCIe ping-pong on QuALITY!
            comp[l] = (torch.stack(K_out, 0), torch.stack(V_out, 0), torch.cat(b_out, 0))
        torch.cuda.synchronize()
        return comp, round((time.perf_counter() - t_c) * 1e3, 2)

    wt_base = json.loads((P2_DIR / "results_qwen3_4b_wikitext_test.json").read_text(encoding="utf-8"))
    q_base = json.loads((P2_DIR / "results_qwen3_4b_quality_record.json").read_text(encoding="utf-8"))

    ARMS = [
        ("eb_coupled_rms", "rms", False),
        ("eb_coupled_vfreeze", "rms", True),
        ("eb_coupled_del", "single_delete", False),
    ]
    wt_out = {}
    for ratio_name, mid_slots in (("4x", 224), ("8x", 112), ("16x", 56)):
        nlls_arms = {nm: [] for nm, _, _ in ARMS}
        nlls_ctrl = []
        ctrl_slots = mid_slots + max(1, int(round(0.02 * mid_slots)))
        for doc in wt_docs:
            pref = torch.tensor([doc[:1024]], dtype=torch.long, device="cuda")
            cont = torch.tensor([doc[1024:1152]], dtype=torch.long, device="cuda")
            with torch.no_grad(), KV.CaptureAllLayersSDPA(36, 8, offload_cpu=True) as cap:
                _ = model(input_ids=pref, use_cache=False)
            for nm, sm, vf in ARMS:
                comp_eb, _ = compact_eb_all_layers(cap.captured, 8, 120, mid_slots, query_mode="recent", score_mode=sm, value_freeze=vf)
                with torch.no_grad(), GQQ.InjectPerHeadBetaCacheSDPA(comp_eb):
                    out = model(input_ids=cont, position_ids=torch.arange(1024, 1152, device="cuda").unsqueeze(0), use_cache=False)
                    nlls_arms[nm].append(float(F.cross_entropy(out.logits[0, :-1].float(), cont[0, 1:]).item()))
                del comp_eb
            comp_c, _ = KV.compact_all_layers(cap.captured, "pa_am_rms", 8, 120, ctrl_slots, query_mode="recent", offload_out=False)
            nll_c, _ = KV.eval_continuation_nll(model, 1024, cont, comp_c)
            nlls_ctrl.append(nll_c)
            del cap, comp_c
        torch.cuda.empty_cache()

        base_pa = wt_base["ratios"][ratio_name]["methods"]["pa_am_rms"]["nlls"]
        wt_out[ratio_name] = {
            "pa_am_rms_base_ppl": round(wt_base["ratios"][ratio_name]["methods"]["pa_am_rms"]["ppl"], 4),
            "pa_am_plus2pct_ctrl_ppl": round(math.exp(float(np.mean(nlls_ctrl))), 4),
            "attn_topk_rms_base_ppl": round(wt_base["ratios"][ratio_name]["methods"]["attn_topk_rms"]["ppl"], 4),
            "arms": {
                nm: {
                    "ppl": round(math.exp(float(np.mean(nlls_arms[nm]))), 4),
                    "wins_vs_pa_am": f"{sum(a < b for a, b in zip(nlls_arms[nm], base_pa))}/24",
                    "wilcoxon_p_vs_pa_am": float(wilcoxon(nlls_arms[nm], base_pa).pvalue),
                    "nlls": nlls_arms[nm],
                }
                for nm, _, _ in ARMS
            },
        }
        print(f"  [WT103 {ratio_name}] { {nm: wt_out[ratio_name]['arms'][nm]['ppl'] for nm, _, _ in ARMS} } | "
              f"PA-AM={wt_out[ratio_name]['pa_am_rms_base_ppl']:.3f} (+2%={wt_out[ratio_name]['pa_am_plus2pct_ctrl_ppl']:.3f}) | "
              f"TopK={wt_out[ratio_name]['attn_topk_rms_base_ppl']:.3f}", flush=True)

    q_out = {}
    for regime in ("context_prefill", "recent"):
        q_out[regime] = {}
        for rname, frac in (("10x", 0.10), ("20x", 0.05)):
            ok_arms = {nm: [] for nm, _, _ in ARMS}
            t_cell = time.perf_counter()
            for rec in quality_recs[:20]:
                pref_str, _ = M.format_quality_parts(rec["article"], rec["questions"][0])
                pref_ids = tok(pref_str, return_tensors="pt", add_special_tokens=False).input_ids
                T_pref = pref_ids.shape[1]
                mid_slots = max(16, int(round((T_pref - 24 - 64) * frac)))
                cap_dict = M.capture_long_prefix_chunked(model, pref_ids.cuda(), 36, 8, chunk_size=512, max_q_capture=128, recent_len=64, offload_cpu=True)
                for nm, sm, vf in ARMS:
                    comp_eb, _ = compact_eb_all_layers(cap_dict, 24, 64, mid_slots, query_mode=regime, score_mode=sm, value_freeze=vf)
                    for q_obj in rec["questions"]:
                        _, suff_str = M.format_quality_parts(rec["article"], q_obj)
                        q_ids = tok(suff_str, return_tensors="pt", add_special_tokens=False).input_ids
                        pos_q = torch.arange(T_pref, T_pref + q_ids.shape[1], device="cuda").unsqueeze(0)
                        with torch.no_grad(), GQQ.InjectPerHeadBetaCacheSDPA(comp_eb):
                            out = model(input_ids=q_ids.cuda(), position_ids=pos_q, use_cache=False)
                        last_l = out.logits[0, -1, :].float()
                        pred = int(np.argmax([float(last_l[tid].item()) for tid in letter_ids])) + 1
                        ok_arms[nm].append(pred == int(q_obj["gold_label"]))
                    del comp_eb
                del cap_dict
                torch.cuda.empty_cache()
            q_out[regime][rname] = {
                "pa_am_base_acc_pct": round(q_base["regimes"][regime][rname]["methods"]["pa_am_rms"]["acc_pct"], 2),
                "attn_topk_base_acc_pct": round(q_base["regimes"][regime][rname]["methods"]["attn_topk_rms"]["acc_pct"], 2),
                "arms": {nm: {"acc_pct": round(100.0 * sum(ok) / len(ok), 2), "correct": int(sum(ok)), "total": len(ok), "ok": ok} for nm, ok in ok_arms.items()},
            }
            print(f"  [QuALITY {regime:15s} {rname}] { {nm: q_out[regime][rname]['arms'][nm]['acc_pct'] for nm, _, _ in ARMS} } | "
                  f"PA-AM={q_out[regime][rname]['pa_am_base_acc_pct']:.2f}% | TopK={q_out[regime][rname]['attn_topk_base_acc_pct']:.2f}% ({time.perf_counter()-t_cell:.1f}s)", flush=True)

    res = {"preregistration": "PREREGISTRATION_GQQ_AND_GQA_EB.md (Amendment 1)", "wikitext103": wt_out, "quality": q_out, "elapsed_s": round(time.perf_counter() - t0, 1)}
    (HERE / "results_exp_b_eb_gqa_qwen3_4b.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"Saved results_exp_b_eb_gqa_qwen3_4b.json in {res['elapsed_s']}s!", flush=True)
    return res


@torch.no_grad()
def quantize_1d_pa_gptq_inplace(model, gptq_chunks, l06_mode_refit: bool = False):
    """
    Fast, RAM-safe, exact 1D PA-GPTQ (Theorem MMA.10b: alpha_diag=0.05, g=128, actorder=True, mse_grid=True)
    matching our #1 baseline `pa_gptq_3.00` (13.569 / 58.66%) identically, with optional zero-cost
    L06.down_proj Mechanism-1 mode scale refit (r=4).
    """
    t0 = time.perf_counter()
    emb0 = torch.cat([model.model.embed_tokens(c.cuda()).cpu() for c in gptq_chunks], dim=0)
    pos_cal = torch.arange(gptq_chunks[0].shape[1], device="cuda").unsqueeze(0)
    cos_sin = model.model.rotary_emb(emb0[:1].cuda(), pos_cal)
    X_cur = emb0
    l06_refit_stats = None

    for l in range(len(model.model.layers)):
        layer = model.model.layers[l]
        lins = GQQ.get_layer_linears(layer)

        # Collect input Hessians H_p on current sequential student inputs (matching gnomon_quant_engine!)
        H_map = {p: torch.zeros((lins[p].in_features, lins[p].in_features), device="cuda", dtype=torch.float32) for p in GQQ.PROJ_NAMES}
        n_tok = {p: 0 for p in GQQ.PROJ_NAMES}
        hs = []
        for p, mod in lins.items():
            def mk_h(pn):
                def _hk(m_, inp, out):
                    x = inp[0].detach().reshape(-1, m_.in_features).float()
                    H_map[pn].addmm_(x.T, x)
                    n_tok[pn] += x.shape[0]
                return _hk
            hs.append(mod.register_forward_hook(mk_h(p)))
        for ci in range(X_cur.shape[0]):
            _ = layer(X_cur[ci : ci + 1].cuda(), position_ids=pos_cal, position_embeddings=cos_sin, use_cache=False)
        for h in hs:
            h.remove()

        for p in GQQ.PROJ_NAMES:
            H_p = H_map.pop(p)
            H_p.div_(max(n_tok[p], 1))
            U_rf = None
            if l06_mode_refit and l == 6 and p == "down_proj":
                torch.cuda.empty_cache()
                _, ev_H = torch.linalg.eigh(0.5 * (H_p + H_p.T))
                U_rf = ev_H[:, -4:].contiguous()
                del ev_H
                torch.cuda.empty_cache()
            Q_deq, st_p = GQQ.gptq_2d_kronecker_quantize_matrix(
                lins[p].weight.data, H_p, None, bits=3, group_size=128,
                alpha_h=0.05, alpha_g=0.0, actorder=True, col_block=128,
                gamma_block_size=None, mse_grid=True,
                G_cross=None, eta_asym=0.0, mode_refit_U_r=U_rf,
            )
            if l06_mode_refit and l == 6 and p == "down_proj":
                l06_refit_stats = st_p.get("mode_refit")
            lins[p].weight.data.copy_(Q_deq.to(lins[p].weight.dtype))
            del H_p, Q_deq, U_rf

        # Advance student hidden states through quantized layer l
        for ci in range(X_cur.shape[0]):
            ys = layer(X_cur[ci : ci + 1].cuda(), position_ids=pos_cal, position_embeddings=cos_sin, use_cache=False)
            X_cur[ci : ci + 1].copy_((ys[0] if isinstance(ys, tuple) else ys).cpu())
        torch.cuda.empty_cache()
        if (l + 1) % 9 == 0:
            print(f"    Layer {l+1:02d}/36 quantized ({time.perf_counter()-t0:.1f}s | peak_vram={torch.cuda.max_memory_allocated()/1e9:.2f} GB)", flush=True)

    del X_cur
    gc.collect()
    torch.cuda.empty_cache()
    return round(time.perf_counter() - t0, 1), l06_refit_stats


def main():
    t_all = time.perf_counter()
    free_b, total_b = torch.cuda.mem_get_info()
    print(f"[GPU Guard] Free VRAM: {free_b/1e9:.2f} / {total_b/1e9:.2f} GB", flush=True)
    assert free_b / 1e9 >= 10.0, "GPU busy!"

    tok = AutoTokenizer.from_pretrained(MODEL_PATH, local_files_only=True)
    test_articles = json.loads(M.TEST_DOCS_PATH.read_text(encoding="utf-8"))["articles"]
    val_articles = json.loads(M.VAL_DOCS_PATH.read_text(encoding="utf-8"))["articles"]
    quality_recs = [json.loads(l) for l in M.QUALITY_PATH.read_text(encoding="utf-8").splitlines()]
    letter_ids = M.get_letter_token_ids(tok)

    wt_docs = []
    for a in test_articles:
        ids = tok.encode(a["text"], add_special_tokens=False)
        if len(ids) >= 1024 + 128:
            wt_docs.append(ids[: 1024 + 128])
            if len(wt_docs) == 24:
                break

    val_stream = []
    for a in val_articles:
        val_stream.extend(tok.encode(a["text"], add_special_tokens=False))
        if len(val_stream) >= 25000:
            break
    fisher_chunks = [torch.tensor([val_stream[i * 256 : (i + 1) * 256]], dtype=torch.long) for i in range(16)]
    gptq_chunks = [torch.tensor([val_stream[i * 512 : (i + 1) * 512]], dtype=torch.long) for i in range(32)]

    # Load pristine Qwen3-4B once -> run PART 1 (Exp B — Coupled EB-GQA!)
    model = M.load_qwen3_direct_cuda(MODEL_PATH)
    run_part1_exp_b(model, tok, wt_docs, quality_recs, letter_ids)

    # Collect moments ONCE on pristine BF16 model (used by Arm 2; ~20s, < 2 GB CPU RAM)
    print("\n================ PART 2: CLEAN 1D PA-GPTQ GQQ ABLATION LADDER ================", flush=True)
    print("  [Prep] Collecting exact V-O & MLP second moments on pristine BF16 model...", flush=True)
    moments = GQQ.collect_vo_and_mlp_second_moments(model, fisher_chunks, 8, 32, 128, device="cuda")

    ablation_out = {
        "baseline_ref": {
            "bf16_ref": {"wt_ppl": 11.7428, "quality_acc_pct": 67.60, "quality_correct": 121},
            "std_gptq_3.00": {"wt_ppl": 13.716, "quality_acc_pct": 56.98, "quality_correct": 102},
            "pa_gptq_3.00": {"wt_ppl": 13.569, "quality_acc_pct": 58.66, "quality_correct": 105},
            "exp_a_full_stack_3.00": {"wt_ppl": 17.173, "quality_acc_pct": 32.40, "quality_correct": 58},
        },
        "arms": {},
    }
    ablation_path = HERE / "results_exp_a_clean_ablations_qwen3_4b.json"

    ARMS_SPEC = [
        ("vo_orth_had_pa_gptq_3.00", "Track 1 Stock-GGUF (TIED=True): V-O Orthogonal H_128 only + 1D PA-GPTQ"),
        ("vo_bal_gmd_c2_perm_l06_pa_gptq_3.00", "Track 1 Stock-GGUF (TIED=True): V-O Balanced-GMD (cond_cap=2.0) + SwiGLU pure Pi + L06 refit + 1D PA-GPTQ"),
        ("paley_resid_vo_had_pa_gptq_3.00", "Track 2 on Qwen3-4B / Track-1 ZERO-EXTRA-BYTES preview for UNTIED Qwen3.8-27B: Flat Paley H_20xH_128 residual + V-O H_128 + 1D PA-GPTQ"),
    ]

    for idx, (arm_name, desc) in enumerate(ARMS_SPEC):
        print(f"\n--- [Clean Arm {idx+1}/3: {arm_name}] ---\n    {desc}", flush=True)
        if idx > 0:
            del model
            gc.collect()
            torch.cuda.empty_cache()
            model = M.load_qwen3_direct_cuda(MODEL_PATH)

        meta = {"description": desc}
        l06_refit = False
        if arm_name == "vo_orth_had_pa_gptq_3.00":
            meta["vo"] = GQQ.fuse_vo_gl_balanced_hadamard(model, moments, mode="orth_hadamard", use_exact_gqa_gramian=True)
        elif arm_name == "vo_bal_gmd_c2_perm_l06_pa_gptq_3.00":
            meta["vo"] = GQQ.fuse_vo_gl_balanced_hadamard(model, moments, mode="gl_balanced_gmd", eps_bal=1e-2, cond_cap=2.0, use_exact_gqa_gramian=True)
            meta["swiglu"] = GQQ.fuse_swiglu_gamma_diagonal(model, moments, scale_clamp=(1.0, 1.0), permute_groups=True)
            l06_refit = True
            # Free 1.89 GB CPU G_o/G_down immediately after Arm 2 (Arm 3 only needs tiny P_v/Q_v_exact!)
            moments["G_o"] = []
            moments["G_down"] = []
            gc.collect()
        elif arm_name == "paley_resid_vo_had_pa_gptq_3.00":
            meta["vo"] = GQQ.fuse_vo_gl_balanced_hadamard(model, moments, mode="orth_hadamard", use_exact_gqa_gramian=True)
            meta["resid"] = GQQ.fuse_residual_ortho_gauge(model, allow_untie_lm_head=True)

        still_tied = model.lm_head.weight.data_ptr() == model.model.embed_tokens.weight.data_ptr()
        fused_ppl = eval_wt_1024_fast(model, wt_docs)
        meta["lm_head_still_tied"] = still_tied
        meta["pre_quant_fused_bf16_wt103_ppl"] = round(fused_ppl, 4)
        print(f"  [Pre-Quant Sanity | TIED={still_tied}] BF16 WT103/test PPL = {fused_ppl:.4f} (pristine=11.7428)", flush=True)

        q_s, rf_st = quantize_1d_pa_gptq_inplace(model, gptq_chunks, l06_mode_refit=l06_refit)
        meta["quant_s"] = q_s
        if rf_st is not None:
            meta["l06_mode_refit"] = rf_st
        ev = M.eval_model_wt_and_quality(model, tok, wt_docs, quality_recs, letter_ids, arm_name)
        ablation_out["arms"][arm_name] = {"meta": meta, "eval": ev}
        ablation_path.write_text(json.dumps(ablation_out, indent=2), encoding="utf-8")
        print(f"  Saved incremental {ablation_path.name} ({arm_name}: WT103={ev['wt_ppl']:.3f} | QuALITY={ev['quality_acc_pct']:.2f}% {ev['quality_correct']}/179)", flush=True)

    print(f"\nALL PARTS COMPLETED CLEANLY in {time.perf_counter()-t_all:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
