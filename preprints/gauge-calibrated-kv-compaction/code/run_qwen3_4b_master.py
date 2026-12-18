# run_qwen3_4b_master.py
# Single-Load SSD Runner (Qwen/Qwen3-4B) executing ALL THREE Preregistered Suites:
#   Phase 1: Paper 2 Untouched WikiText-103/test KV Compaction (24 docs, 4x/8x/16x, ALL 36 layers)
#   Phase 2: Official NYU QuALITY v1.0.1 dev Record vs MIT arXiv:2602.16284 (20 untruncated articles, ~200 MCQs, 10x & 20x)
#   Phase 3: Qwen3-4B Weight-Quantization Kill-Shot Pilot (exact 3.00 & 2.50 bpw, RTN / Std-GPTQ / PA-GPTQ / Gnomon Mixed)
#            evaluated on BOTH WikiText-103/test AND OOD QuALITY + Orthogonal Weight x KV Stack!
import gc
import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
import torch
import torch.nn.functional as F
from safetensors.torch import load_file
from scipy.stats import binomtest, wilcoxon
from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer
from transformers.cache_utils import DynamicCache

HERE = Path(__file__).resolve().parent
QUANT_DIR = Path(r".")
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(QUANT_DIR))

import e2e_kv_engine as E  # noqa: E402
import gnomon_quant_engine as Q  # noqa: E402

MODEL_PATH = r"Qwen/Qwen3-4B"
TEST_DOCS_PATH = HERE / "data_cache" / "wikitext103_test_docs.json"
VAL_DOCS_PATH = Path(r"output\2026-12-17_gnomon-circuit-construction-sprint1\data_manifest\wikitext103_val_docs.json")
QUALITY_PATH = HERE / "data_cache" / "QuALITY.v1.0.1.htmlstripped.dev"
QUANT_CACHE = QUANT_DIR / "quant_cache"
QUANT_CACHE.mkdir(parents=True, exist_ok=True)
(QUANT_DIR / ".gitignore").write_text("quant_cache/\n", encoding="utf-8")


def paired_wilcoxon(cand, base):
    c = np.asarray(cand, dtype=np.float64)
    b = np.asarray(base, dtype=np.float64)
    diff = c - b
    try:
        p = float(wilcoxon(c, b, alternative="less").pvalue)
    except Exception:
        p = 1.0
    return {"wins": int(np.sum(diff < 0)), "ties": int(np.sum(diff == 0)), "n": len(c), "wilcoxon_p_less": p}


def mcnemar_exact(cand_ok: List[bool], base_ok: List[bool]):
    b_only = sum((not c) and b for c, b in zip(cand_ok, base_ok))
    c_only = sum(c and (not b) for c, b in zip(cand_ok, base_ok))
    n_disc = b_only + c_only
    p_two = float(binomtest(c_only, n_disc, 0.5, alternative="two-sided").pvalue) if n_disc > 0 else 1.0
    p_gt = float(binomtest(c_only, n_disc, 0.5, alternative="greater").pvalue) if n_disc > 0 else 1.0
    return {"cand_only": c_only, "base_only": b_only, "mcnemar_p_two": p_two, "mcnemar_p_greater": p_gt}


def format_quality_parts(article: str, q_obj: dict) -> Tuple[str, str]:
    """Exact deterministic non-thinking Qwen3 chat prompt splitting passage prefix from MCQ suffix."""
    prefix = (
        "<|im_start|>system\nYou are a careful reading comprehension assistant.<|im_end|>\n"
        "<|im_start|>user\nRead the following passage carefully and answer the multiple-choice question that follows.\n\n"
        f"Passagn"
    )
    opts = q_obj["options"]
    suffix = (
        f"Question: {q_obj['question']}\n"
        f"A. {opts[0]}\n"
        f"B. {opts[1]}\n"
        f"C. {opts[2]}\n"
        f"D. {opts[3]}\n"
        "Answer with only the single letter (A, B, C, or D).<|im_end|>\n"
        "<|im_start|>assistant\n<think>\n\n</think>\n\nThe answer is "
    )
    return prefix, suffix


def get_letter_token_ids(tok) -> List[int]:
    ids = []
    for ch in ("A", "B", "C", "D"):
        enc = tok.encode(ch, add_special_tokens=False)
        assert len(enc) == 1, f"Letter {ch} tokenized to {enc}"
        ids.append(enc[0])
    return ids


@torch.no_grad()
def run_phase1_wikitext_kv(model, tok, test_articles):
    print("\n================ PHASE 1: Qwen3-4B WikiText-103/test KV Compaction ================", flush=True)
    nL = model.config.num_hidden_layers
    nKV = model.config.num_key_value_heads
    N_DOCS = 24
    PREFIX_LEN = 1024
    CONT_LEN = 128
    SINK_LEN = 8
    RECENT_LEN = 120
    RATIOS = [("4x", 224), ("8x", 112), ("16x", 56)]
    METHODS = [
        "streaming_recency",
        "attn_topk_rms",
        "attn_topk_max",
        "mit_am_rms_pg2",
        "mit_am_rms_ridge0",
        "pa_am_rms",
        "pa_am_max",
        "max_nbac85_cent",
        "rg_pa_nbac85_rms",
    ]

    docs, titles = [], []
    for a in test_articles:
        ids = tok.encode(a["text"], add_special_tokens=False)
        if len(ids) >= PREFIX_LEN + CONT_LEN:
            docs.append(ids[: PREFIX_LEN + CONT_LEN])
            titles.append(a.get("title", ""))
            if len(docs) == N_DOCS:
                break
    assert len(docs) == N_DOCS

    parity = E.verify_full_kv_parity(model, torch.tensor([docs[0]], device="cuda"), PREFIX_LEN, nL, nKV)
    print(f"  [Qwen3-4B Parity] nll_err={parity['nll_err']:.2e} max_logit_err={parity['max_logit_err']:.2e}", flush=True)
    assert parity["nll_err"] < 1e-2, f"Parity failed: {parity}"

    res = {
        "preregistration": "PREREGISTRATION_E2E_RECORD.md",
        "prereg_sha256": "EA9ABB15274F45C98C9B3FF58C590C6103A4E378B6B739A33D5C3523A1F666FC",
        "model": "Qwen/Qwen3-4B",
        "n_docs": N_DOCS,
        "prefix_len": PREFIX_LEN,
        "cont_len": CONT_LEN,
        "parity": parity,
        "doc_titles": titles,
        "ratios": {},
    }

    # Stream doc-by-doc to keep VRAM ultra-low (< 9.0 GB)
    full_nlls = []
    acc_nlls = {r: {m: [] for m in METHODS} for r, _ in RATIOS}
    acc_ms = {r: {m: [] for m in METHODS} for r, _ in RATIOS}
    acc_trop = {r: {m: [] for m in METHODS} for r, _ in RATIOS}

    t0 = time.perf_counter()
    for di, ids in enumerate(docs):
        full_t = torch.tensor([ids], device="cuda")
        pref, cont = full_t[:, :PREFIX_LEN], full_t[:, PREFIX_LEN:]
        with E.CaptureAllLayersSDPA(nL, nKV, offload_cpu=False, max_q_capture=256, recent_len=RECENT_LEN) as cap:
            _ = model.model(input_ids=pref, use_cache=False)
        comp_f = {l: (cap.captured[l]["K"], cap.captured[l]["V"], None) for l in range(nL)}
        full_nlls.append(E.eval_continuation_nll(model, PREFIX_LEN, cont, comp_f)[0])

        for rname, mid_slots in RATIOS:
            for m in METHODS:
                comp, st = E.compact_all_layers(
                    cap.captured, m, SINK_LEN, RECENT_LEN, mid_slots, query_mode="recent", use_power_iter=True
                )
                nll, _ = E.eval_continuation_nll(model, PREFIX_LEN, cont, comp)
                acc_nlls[rname][m].append(nll)
                acc_ms[rname][m].append(st["compress_ms_total"])
                acc_trop[rname][m].append(st["tropical_pct"])
                del comp
        del cap
        if (di + 1) % 6 == 0 or di == N_DOCS - 1:
            print(f"  [Phase 1 progress] doc {di+1}/{N_DOCS} ({time.perf_counter()-t0:.1f}s)", flush=True)

    base_ppl = math.exp(float(np.mean(full_nlls)))
    print(f"  Qwen3-4B Full KV PPL ({N_DOCS} test docs) = {base_ppl:.3f}", flush=True)
    for rname, mid_slots in RATIOS:
        r_rec = {"mid_slots": mid_slots, "full_kv_ppl": base_ppl, "full_kv_nlls": full_nlls, "methods": {}, "paired_tests": {}}
        print(f"\n  --- Qwen3-4B [{rname} ({mid_slots} mid slots)] ---", flush=True)
        for m in METHODS:
            ppl = math.exp(float(np.mean(acc_nlls[rname][m])))
            r_rec["methods"][m] = {
                "ppl": ppl,
                "dppl": ppl - base_ppl,
                "mean_nll": float(np.mean(acc_nlls[rname][m])),
                "nlls": acc_nlls[rname][m],
                "mean_ms": float(np.mean(acc_ms[rname][m])),
                "mean_tropical_pct": float(np.mean(acc_trop[rname][m])),
            }
            print(
                f"    {m:20s}: PPL={ppl:12.3f} (dPPL={ppl-base_ppl:+10.3f}) | ms={np.mean(acc_ms[rname][m]):6.1f} | trop={np.mean(acc_trop[rname][m]):4.1f}%",
                flush=True,
            )
        for cand in ("pa_am_rms", "pa_am_max", "rg_pa_nbac85_rms"):
            for base in ("attn_topk_rms", "attn_topk_max", "mit_am_rms_pg2", "mit_am_rms_ridge0"):
                r_rec["paired_tests"][f"{cand}_vs_{base}"] = paired_wilcoxon(acc_nlls[rname][cand], acc_nlls[rname][base])
        res["ratios"][rname] = r_rec

    res["elapsed_s"] = round(time.perf_counter() - t0, 1)
    out_p = HERE / "results_qwen3_4b_wikitext_test.json"
    out_p.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"  [Phase 1 SAVED] {out_p} ({res['elapsed_s']}s)", flush=True)
    return docs, res


@torch.no_grad()
def capture_long_prefix_chunked(
    model,
    pref_t: torch.Tensor,
    num_layers: int,
    num_kv_heads: int,
    chunk_size: int = 512,
    max_q_capture: int = 128,
    recent_len: int = 64,
    offload_cpu: bool = True,
):
    """
    Exact chunked prefill for arbitrarily long articles (e.g., 9,000-token QuALITY stories) on 12 GB VRAM!
    Cuts peak SDPA attention matrix from O(T^2) (~5.5 GB) to O(chunk * T) (~300 MB) while producing
    BIT-EXACT post-k_norm, post-RoPE (K, V) via DynamicCache and subsampled (Q_ctx, Q_recent)!
    """
    T_pref = pref_t.shape[1]
    pkv = DynamicCache()
    # Precompute exact global token indices we want to keep for Q_ctx and Q_recent
    ctx_global = set(torch.linspace(0, T_pref - 1, min(max_q_capture, T_pref)).long().tolist())
    rec_start = max(0, T_pref - recent_len)

    q_ctx_chunks = {l: [] for l in range(num_layers)}
    q_rec_chunks = {l: [] for l in range(num_layers)}
    scales = {}
    H_q_box = [None]

    orig_sdpa = F.scaled_dot_product_attention
    layer_counter = [0]
    chunk_span = [0, 0]

    def wrapped_sdpa(query, key, value, attn_mask=None, dropout_p=0.0, is_causal=False, scale=None, **kwargs):
        l_idx = layer_counter[0]
        layer_counter[0] += 1
        s0, e0 = chunk_span[0], chunk_span[1]
        if l_idx < num_layers:
            q0 = query[0].detach()  # (H_q, chunk_len, dk)
            if H_q_box[0] is None:
                H_q_box[0] = q0.shape[0]
            if l_idx not in scales:
                dk = q0.shape[-1]
                scales[l_idx] = (1.0 / math.sqrt(dk)) if scale is None else float(scale)
            # Extract ctx indices falling in [s0, e0)
            local_ctx = [g - s0 for g in range(s0, e0) if g in ctx_global]
            if local_ctx:
                idx_t = torch.tensor(local_ctx, device=q0.device, dtype=torch.long)
                qc = q0[:, idx_t, :]
                q_ctx_chunks[l_idx].append(qc.cpu() if offload_cpu else qc)
            # Extract recent indices falling in [max(s0, rec_start), e0)
            if e0 > rec_start:
                r0 = max(s0, rec_start) - s0
                qr = q0[:, r0:, :]
                q_rec_chunks[l_idx].append(qr.cpu() if offload_cpu else qr)
        return orig_sdpa(
            query, key, value,
            attn_mask=attn_mask, dropout_p=dropout_p, is_causal=is_causal, scale=scale, **kwargs
        )

    F.scaled_dot_product_attention = wrapped_sdpa
    try:
        for s0 in range(0, T_pref, chunk_size):
            e0 = min(s0 + chunk_size, T_pref)
            chunk_span[0], chunk_span[1] = s0, e0
            layer_counter[0] = 0
            chunk_ids = pref_t[:, s0:e0]
            pos_ids = torch.arange(s0, e0, device=pref_t.device).unsqueeze(0)
            _ = model.model(input_ids=chunk_ids, position_ids=pos_ids, past_key_values=pkv, use_cache=True)
    finally:
        F.scaled_dot_product_attention = orig_sdpa

    captured = {}
    for l in range(num_layers):
        kl = pkv.layers[l].keys[0].detach()
        vl = pkv.layers[l].values[0].detach()
        if offload_cpu:
            kl = kl.cpu()
            vl = vl.cpu()
        captured[l] = {
            "Q_ctx": torch.cat(q_ctx_chunks[l], dim=1),
            "Q_recent": torch.cat(q_rec_chunks[l], dim=1),
            "H_q": H_q_box[0],
            "T": T_pref,
            "K": kl,
            "V": vl,
            "scale": scales[l],
        }
    del pkv, q_ctx_chunks, q_rec_chunks
    torch.cuda.empty_cache()
    return captured


@torch.no_grad()
def run_phase2_quality_record(model, tok, quality_recs, letter_ids):
    print("\n================ PHASE 2: Official NYU QuALITY v1.0.1 dev Record (Qwen3-4B) ================", flush=True)
    nL = model.config.num_hidden_layers
    nKV = model.config.num_key_value_heads
    N_ARTICLES = 20
    SINK_LEN = 24
    RECENT_LEN = 64
    RATIOS = [("10x", 0.10), ("20x", 0.05)]
    REGIMES = ["context_prefill", "recent"]
    METHODS = ["attn_topk_rms", "mit_am_rms_pg2", "mit_am_rms_ridge0", "pa_am_rms", "rg_pa_nbac85_rms"]

    selected = quality_recs[:N_ARTICLES]
    total_qs = sum(len(r["questions"]) for r in selected)
    print(f"  Evaluating first {N_ARTICLES} official QuALITY articles ({total_qs} MCQs, ZERO truncation!)", flush=True)

    full_correct = []
    # acc[regime][ratio][method] -> list of bools + list of ms
    ok_map = {reg: {rn: {m: [] for m in METHODS} for rn, _ in RATIOS} for reg in REGIMES}
    ms_map = {reg: {rn: {m: [] for m in METHODS} for rn, _ in RATIOS} for reg in REGIMES}
    trop_map = {reg: {rn: {m: [] for m in METHODS} for rn, _ in RATIOS} for reg in REGIMES}
    art_meta = []

    t0 = time.perf_counter()
    for ai, rec in enumerate(selected):
        prefix_str, _ = format_quality_parts(rec["article"], rec["questions"][0])
        pref_ids = tok.encode(prefix_str, add_special_tokens=False)
        T_pref = len(pref_ids)
        pref_t = torch.tensor([pref_ids], device="cuda")

        q_tensors = []
        q_golds = []
        for q in rec["questions"]:
            _, suf_str = format_quality_parts(rec["article"], q)
            q_ids = tok.encode(suf_str, add_special_tokens=False)
            q_tensors.append(torch.tensor([q_ids], device="cuda"))
            q_golds.append(int(q["gold_label"]))
        art_meta.append({"article_id": rec["article_id"], "T_pref": T_pref, "n_qs": len(q_golds)})

        # Capture full untruncated article KV once on CPU via exact chunked prefill (zero OOM even at 10K tokens!)
        cap_dict = capture_long_prefix_chunked(
            model, pref_t, nL, nKV, chunk_size=512, max_q_capture=128, recent_len=RECENT_LEN, offload_cpu=True
        )

        # Full KV accuracy (keep Full KV on GPU briefly during the ~10 MCQs -> 10x faster, then free!)
        comp_f = {l: (cap_dict[l]["K"].cuda(), cap_dict[l]["V"].cuda(), None) for l in range(nL)}
        for qt, gold in zip(q_tensors, q_golds):
            pred, _ = E.eval_mcq_letter_logits(model, T_pref, qt, letter_ids, comp_f)
            full_correct.append(pred == gold)
        del comp_f
        torch.cuda.empty_cache()

        mid_len = T_pref - SINK_LEN - RECENT_LEN
        for reg in REGIMES:
            for rname, frac in RATIOS:
                mid_slots = max(16, int(round(mid_len * frac)))
                if mid_slots % 2 == 1:
                    mid_slots += 1
                for m in METHODS:
                    comp, st = E.compact_all_layers(
                        cap_dict, m, SINK_LEN, RECENT_LEN, mid_slots,
                        query_mode=reg, max_ref_queries=512, use_power_iter=True, offload_out=False,
                    )
                    ms_map[reg][rname][m].append(st["compress_ms_total"])
                    trop_map[reg][rname][m].append(st["tropical_pct"])
                    for qt, gold in zip(q_tensors, q_golds):
                        pred, _ = E.eval_mcq_letter_logits(model, T_pref, qt, letter_ids, comp)
                        ok_map[reg][rname][m].append(pred == gold)
                    del comp
        del cap_dict
        torch.cuda.empty_cache()
        fc_acc = 100.0 * sum(full_correct) / len(full_correct)
        pa10 = 100.0 * sum(ok_map["context_prefill"]["10x"]["pa_am_rms"]) / len(full_correct)
        mit10 = 100.0 * sum(ok_map["context_prefill"]["10x"]["mit_am_rms_pg2"]) / len(full_correct)
        topk10 = 100.0 * sum(ok_map["context_prefill"]["10x"]["attn_topk_rms"]) / len(full_correct)
        pa10r = 100.0 * sum(ok_map["recent"]["10x"]["pa_am_rms"]) / len(full_correct)
        mit10r = 100.0 * sum(ok_map["recent"]["10x"]["mit_am_rms_pg2"]) / len(full_correct)
        print(
            f"  [QuALITY {ai+1:2d}/{N_ARTICLES}] T={T_pref:4d} qs={len(full_correct):3d} | "
            f"Full={fc_acc:5.1f}% | ctx10x: PA={pa10:5.1f}% MIT={mit10:5.1f}% TopK={topk10:5.1f}% | "
            f"rec10x: PA={pa10r:5.1f}% MIT={mit10r:5.1f}% | {time.perf_counter()-t0:.1f}s",
            flush=True,
        )

    full_acc = 100.0 * sum(full_correct) / len(full_correct)
    res = {
        "preregistration": "PREREGISTRATION_E2E_RECORD.md",
        "prereg_sha256": "EA9ABB15274F45C98C9B3FF58C590C6103A4E378B6B739A33D5C3523A1F666FC",
        "model": "Qwen/Qwen3-4B",
        "n_articles": N_ARTICLES,
        "total_qs": len(full_correct),
        "full_kv_acc_pct": full_acc,
        "full_kv_correct": int(sum(full_correct)),
        "article_meta": art_meta,
        "regimes": {},
    }
    print(f"\n  >>> Qwen3-4B QuALITY Full KV Accuracy ({len(full_correct)} MCQs) = {full_acc:.2f}% ({sum(full_correct)}/{len(full_correct)})", flush=True)
    for reg in REGIMES:
        res["regimes"][reg] = {}
        for rname, frac in RATIOS:
            print(f"\n  --- QuALITY [{reg} | {rname} ({int(frac*100)}%)] ---", flush=True)
            block = {"methods": {}, "mcnemar": {}}
            for m in METHODS:
                ok = ok_map[reg][rname][m]
                acc = 100.0 * sum(ok) / len(ok)
                block["methods"][m] = {
                    "acc_pct": acc,
                    "correct": int(sum(ok)),
                    "total": len(ok),
                    "retention_pct": 100.0 * acc / max(full_acc, 1e-6),
                    "mean_ms": float(np.mean(ms_map[reg][rname][m])),
                    "mean_tropical_pct": float(np.mean(trop_map[reg][rname][m])),
                }
                print(
                    f"    {m:20s}: Acc={acc:6.2f}% ({sum(ok):3d}/{len(ok)}) | ret={100*acc/max(full_acc,1e-6):5.1f}% | ms={np.mean(ms_map[reg][rname][m]):7.1f} | trop={np.mean(trop_map[reg][rname][m]):4.1f}%",
                    flush=True,
                )
            for cand in ("pa_am_rms", "rg_pa_nbac85_rms"):
                for base in ("attn_topk_rms", "mit_am_rms_pg2", "mit_am_rms_ridge0"):
                    block["mcnemar"][f"{cand}_vs_{base}"] = mcnemar_exact(ok_map[reg][rname][cand], ok_map[reg][rname][base])
            res["regimes"][reg][rname] = block

    res["elapsed_s"] = round(time.perf_counter() - t0, 1)
    out_p = HERE / "results_qwen3_4b_quality_record.json"
    out_p.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"  [Phase 2 SAVED] {out_p} ({res['elapsed_s']}s)", flush=True)
    return res


@torch.no_grad()
def eval_model_wt_and_quality(model, tok, wt_docs, quality_recs, letter_ids, label: str):
    """Evaluate a loaded (BF16 or quantized) Qwen3-4B on BOTH WikiText-103/test (24 docs) AND QuALITY (20 articles)."""
    t0 = time.perf_counter()
    nlls = []
    for ids in wt_docs:
        t = torch.tensor([ids[:1024]], device="cuda")
        out = model(input_ids=t, use_cache=False)
        logits = out.logits[0, :-1, :].float()
        targets = t[0, 1:]
        nlls.append(float(F.cross_entropy(logits, targets, reduction="mean").item()))
        del out, logits
    wt_ppl = math.exp(float(np.mean(nlls)))

    # QuALITY 20 untruncated articles using direct prefix KV capture + question forward
    nL = model.config.num_hidden_layers
    nKV = model.config.num_key_value_heads
    q_ok = []
    for rec in quality_recs[:20]:
        prefix_str, _ = format_quality_parts(rec["article"], rec["questions"][0])
        pref_ids = tok.encode(prefix_str, add_special_tokens=False)
        T_pref = len(pref_ids)
        pref_t = torch.tensor([pref_ids], device="cuda")
        cap_dict = capture_long_prefix_chunked(
            model, pref_t, nL, nKV, chunk_size=512, max_q_capture=16, recent_len=16, offload_cpu=True
        )
        comp_f = {l: (cap_dict[l]["K"], cap_dict[l]["V"], None) for l in range(nL)}
        for q in rec["questions"]:
            _, suf_str = format_quality_parts(rec["article"], q)
            qt = torch.tensor([tok.encode(suf_str, add_special_tokens=False)], device="cuda")
            pred, _ = E.eval_mcq_letter_logits(model, T_pref, qt, letter_ids, comp_f)
            q_ok.append(pred == int(q["gold_label"]))
        del cap_dict, comp_f
        torch.cuda.empty_cache()
    q_acc = 100.0 * sum(q_ok) / len(q_ok)
    dt = round(time.perf_counter() - t0, 1)
    print(f"    [{label:24s}] WT103/test PPL={wt_ppl:7.3f} | QuALITY Acc={q_acc:6.2f}% ({sum(q_ok)}/{len(q_ok)}) | {dt}s", flush=True)
    return {"wt_ppl": wt_ppl, "wt_nlls": nlls, "quality_acc_pct": q_acc, "quality_correct": int(sum(q_ok)), "quality_total": len(q_ok), "quality_ok": q_ok, "eval_s": dt}


def run_phase3_weight_quant_pilot(model, tok, wt_docs, val_articles, quality_recs, letter_ids, bf16_quality_res):
    print("\n================ PHASE 3: Qwen3-4B Weight-Quantization Kill-Shot Pilot ================", flush=True)
    t0 = time.perf_counter()
    num_layers = len(model.model.layers)

    # Build strict WikiText-103/validation calibration chunks (ZERO overlap with test or QuALITY!)
    val_stream = []
    for a in val_articles:
        val_stream.extend(tok.encode(a["text"], add_special_tokens=False))
        if len(val_stream) >= 25000:
            break
    fisher_chunks = [torch.tensor([val_stream[i * 256 : (i + 1) * 256]], dtype=torch.long) for i in range(16)]
    gptq_chunks = [torch.tensor([val_stream[i * 512 : (i + 1) * 512]], dtype=torch.long) for i in range(32)]

    # Step 3A: Evaluate BF16 reference on WikiText-103/test (1024-tok full PPL) + reuse BF16 QuALITY!
    print("  [Step 3A] Evaluating BF16 reference on WikiText-103/test (1024-tok)...", flush=True)
    bf16_wt_nlls = []
    with torch.no_grad():
        for ids in wt_docs:
            t = torch.tensor([ids[:1024]], device="cuda")
            out = model(input_ids=t, use_cache=False)
            bf16_wt_nlls.append(float(F.cross_entropy(out.logits[0, :-1, :].float(), t[0, 1:], reduction="mean").item()))
            del out
    bf16_wt_ppl = math.exp(float(np.mean(bf16_wt_nlls)))
    bf16_q_acc = bf16_quality_res["full_kv_acc_pct"]
    print(f"    [bf16_ref                ] WT103/test PPL={bf16_wt_ppl:7.3f} | QuALITY Acc={bf16_q_acc:6.2f}% ({bf16_quality_res['full_kv_correct']}/{bf16_quality_res['total_qs']})", flush=True)

    # Step 3B: Theorem P.1 + MMA.8 + T1.6 Kronecker Target-Priced Fisher Sensitivity
    print("  [Step 3B] Computing Kronecker Target-Priced Fisher across all 252 matrices (16 val chunks)...", flush=True)
    sens_table, fisher_summary = Q.compute_target_priced_fisher(model, fisher_chunks, group_size=128, device="cuda")
    print(f"    Fisher done in {fisher_summary['fisher_elapsed_s']}s. Mean D2/param by projection:", flush=True)
    for p, val in sorted(fisher_summary["mean_D2_per_param_by_proj"].items(), key=lambda x: -x[1]):
        print(f"      {p:10s}: {val:.4e}", flush=True)

    # Step 3C: Solve exact matched-bpw knapsack allocations!
    alloc_uniform_3 = {k: 3 for k in sens_table}
    alloc_gnomon_300, bpw_gnomon_300 = Q.solve_target_priced_bit_allocation(sens_table, 3.000, 2, 4)
    alloc_naive_250, bpw_naive_250 = Q.build_naive_mixed_allocation(sens_table, 2.500)
    alloc_gnomon_250, bpw_gnomon_250 = Q.solve_target_priced_bit_allocation(sens_table, 2.500, 2, 4)

    def summarize_alloc(al):
        by_p = {p: [] for p in Q.PROJ_NAMES}
        counts = {2: 0, 3: 0, 4: 0}
        for k, b in al.items():
            counts[b] += 1
            by_p[sens_table[k]["proj"]].append(b)
        return {"bit_counts": counts, "mean_bits_by_proj": {p: round(float(np.mean(by_p[p])), 3) for p in Q.PROJ_NAMES}}

    print(f"  [Step 3C] Exact Matched-BPW Allocations:", flush=True)
    print(f"    gnomon_mixed_3.00: bpw={bpw_gnomon_300:.4f} | {summarize_alloc(alloc_gnomon_300)}", flush=True)
    print(f"    naive_mixed_2.50 : bpw={bpw_naive_250:.4f} | {summarize_alloc(alloc_naive_250)}", flush=True)
    print(f"    gnomon_mixed_2.50: bpw={bpw_gnomon_250:.4f} | {summarize_alloc(alloc_gnomon_250)}", flush=True)

    # Step 3D: Single-Pass Streaming Sequential Error-Propagated Quantization of ALL 6 Models!
    # Keep ONLY 5 compact 84 MB hidden-state tensors in CPU RAM (420 MB total) while BF16 stays untouched on GPU!
    print("  [Step 3D] Running single-pass sequential GPTQ sweep across all 36 layers & 6 quantizers...", flush=True)
    gptq_specs = [
        ("std_gptq_3.00", alloc_uniform_3, "isotropic"),
        ("pa_gptq_3.00", alloc_uniform_3, "prior_anchored"),
        ("gnomon_mixed_3.00", alloc_gnomon_300, "prior_anchored"),
        ("naive_mixed_gptq_2.50", alloc_naive_250, "isotropic"),
        ("gnomon_mixed_2.50", alloc_gnomon_250, "prior_anchored"),
    ]
    all_methods = ["rtn_3.00"] + [s[0] for s in gptq_specs]
    for mname in all_methods:
        (QUANT_CACHE / mname).mkdir(parents=True, exist_ok=True)

    # Compute initial embeddings for the 32 calibration chunks (shape: 32 x 512 x 2560 bf16 = 83.9 MB)
    with torch.no_grad():
        emb0 = torch.cat([model.model.embed_tokens(c.cuda()).cpu() for c in gptq_chunks], dim=0)  # (32, 512, 2560)
        pos_ids_cal = torch.arange(512, device="cuda").unsqueeze(0)
        cos_sin = model.model.rotary_emb(emb0[:1].cuda(), pos_ids_cal)
    hidden_bufs = {mname: emb0.clone() for mname, _, _ in gptq_specs}
    del emb0

    t_sweep = time.perf_counter()
    with torch.no_grad():
        for l in range(num_layers):
            layer = model.model.layers[l]
            lins = Q.get_layer_linears(layer)
            # Snapshot layer l's original BF16 weights on CPU (202 MB, keeps GPU headroom >= 3.2 GB!)
            orig_W_cpu = {p: mod.weight.data.detach().cpu().clone() for p, mod in lins.items()}

            # 1) RTN 3.00 (no Hessian needed!)
            rtn_pack = {}
            for p, mod in lins.items():
                _, pk = Q.quantize_rtn_matrix(mod.weight.data, 3, group_size=128, mse_grid=True)
                rtn_pack[p] = pk
            torch.save(rtn_pack, QUANT_CACHE / "rtn_3.00" / f"L{l:02d}.pt")
            del rtn_pack

            # 2) All 5 sequential error-propagated GPTQ methods!
            for mname, alloc, damp_mode in gptq_specs:
                # Accumulate the 4 distinct input Hessians H_qkv, H_o, H_gu, H_down on GPU
                H_map = {
                    "q_proj": torch.zeros((lins["q_proj"].in_features, lins["q_proj"].in_features), device="cuda", dtype=torch.float32),
                    "o_proj": torch.zeros((lins["o_proj"].in_features, lins["o_proj"].in_features), device="cuda", dtype=torch.float32),
                    "gate_proj": torch.zeros((lins["gate_proj"].in_features, lins["gate_proj"].in_features), device="cuda", dtype=torch.float32),
                    "down_proj": torch.zeros((lins["down_proj"].in_features, lins["down_proj"].in_features), device="cuda", dtype=torch.float32),
                }
                n_toks = 0
                handles = []
                for hkey in ("q_proj", "o_proj", "gate_proj", "down_proj"):
                    def make_h(hk):
                        def _fn(mod, inp, out):
                            x = inp[0].reshape(-1, mod.in_features).float()
                            H_map[hk].addmm_(x.T, x)
                        return _fn
                    handles.append(lins[hkey].register_forward_hook(make_h(hkey)))

                X_buf = hidden_bufs[mname]
                for ci in range(X_buf.shape[0]):
                    xc = X_buf[ci : ci + 1].cuda()
                    _ = layer(xc, attention_mask=None, position_ids=pos_ids_cal, position_embeddings=cos_sin, use_cache=False)
                    n_toks += xc.shape[1]
                for h in handles:
                    h.remove()

                scale_h = 2.0 / float(n_toks)
                for hk in H_map:
                    H_map[hk].mul_(scale_h)

                # Quantize all 7 matrices of layer l, freeing each Hessian immediately after use!
                layer_pack = {}
                for grp_hkey, projs in [
                    ("q_proj", ("q_proj", "k_proj", "v_proj")),
                    ("o_proj", ("o_proj",)),
                    ("gate_proj", ("gate_proj", "up_proj")),
                    ("down_proj", ("down_proj",)),
                ]:
                    H_use = H_map.pop(grp_hkey)
                    for p in projs:
                        mod = lins[p]
                        bits = alloc[f"L{l:02d}.{p}"]
                        Wq, pk = Q.gptq_quantize_matrix(
                            mod.weight.data, H_use, bits=bits, group_size=128,
                            damp_mode=damp_mode, damp_val=0.01, alpha_diag=0.05,
                            actorder=True, blocksize=128, mse_grid=True,
                        )
                        layer_pack[p] = pk
                        mod.weight.data.copy_(Wq.to(mod.weight.dtype))
                        del Wq
                    del H_use
                torch.save(layer_pack, QUANT_CACHE / mname / f"L{l:02d}.pt")
                del layer_pack, H_map

                # Propagate quantized layer l's output activations into X_buf in-place!
                for ci in range(X_buf.shape[0]):
                    xc = X_buf[ci : ci + 1].cuda()
                    yc = layer(xc, attention_mask=None, position_ids=pos_ids_cal, position_embeddings=cos_sin, use_cache=False)
                    X_buf[ci : ci + 1].copy_(yc.cpu())

                # Restore untouched BF16 weights from CPU snapshot before next method!
                for p, mod in lins.items():
                    mod.weight.data.copy_(orig_W_cpu[p].to("cuda"))

            del orig_W_cpu
            torch.cuda.empty_cache()
            if (l + 1) % 6 == 0 or l == num_layers - 1:
                print(f"    [Sweep progress] layer {l+1}/{num_layers} ({time.perf_counter()-t_sweep:.1f}s)", flush=True)

    del hidden_bufs
    gc.collect()
    torch.cuda.empty_cache()

    # Step 3E: Unpack & Evaluate ALL 6 Quantized Models on Untouched WikiText-103/test AND OOD QuALITY!
    print("  [Step 3E] Evaluating ALL 6 quantized Qwen3-4B models on WikiText-103/test & OOD QuALITY...", flush=True)
    eval_results = {
        "bf16_ref": {
            "payload_bpw": 16.000,
            "eff_bpw_with_meta": 16.000,
            "wt_ppl": bf16_wt_ppl,
            "wt_nlls": bf16_wt_nlls,
            "quality_acc_pct": bf16_q_acc,
            "quality_correct": bf16_quality_res["full_kv_correct"],
            "quality_total": bf16_quality_res["total_qs"],
        }
    }
    bpw_lookup = {
        "rtn_3.00": 3.000,
        "std_gptq_3.00": 3.000,
        "pa_gptq_3.00": 3.000,
        "gnomon_mixed_3.00": bpw_gnomon_300,
        "naive_mixed_gptq_2.50": bpw_naive_250,
        "gnomon_mixed_2.50": bpw_gnomon_250,
    }
    for mname in all_methods:
        with torch.no_grad():
            for l in range(num_layers):
                pk_l = torch.load(QUANT_CACHE / mname / f"L{l:02d}.pt", map_location="cpu", weights_only=False)
                lins = Q.get_layer_linears(model.model.layers[l])
                for p, mod in lins.items():
                    mod.weight.data.copy_(Q.unpack_quant_tensor(pk_l[p], device="cuda", dtype=mod.weight.dtype))
                del pk_l
        ev = eval_model_wt_and_quality(model, tok, wt_docs, quality_recs, letter_ids, mname)
        ev["payload_bpw"] = round(bpw_lookup[mname], 4)
        ev["eff_bpw_with_meta"] = round(bpw_lookup[mname] + 0.25, 4)  # fp16 scale + u8/fp16 zero per g=128
        eval_results[mname] = ev

        # Bonus Orthogonal Stack Test when gnomon_mixed_3.00 is loaded on GPU!
        if mname == "gnomon_mixed_3.00":
            print("  [Bonus Orthogonal Stack] Testing gnomon_mixed_3.00 weights + 8x rg_pa_nbac85_rms KV compaction...", flush=True)
            nL = model.config.num_hidden_layers
            nKV = model.config.num_key_value_heads
            stack_full, stack_8x, stack_topk = [], [], []
            with torch.no_grad():
                for ids in wt_docs:
                    full_t = torch.tensor([ids], device="cuda")
                    pref, cont = full_t[:, :1024], full_t[:, 1024:]
                    with E.CaptureAllLayersSDPA(nL, nKV, offload_cpu=False, max_q_capture=256, recent_len=120) as cap:
                        _ = model.model(input_ids=pref, use_cache=False)
                    comp_f = {li: (cap.captured[li]["K"], cap.captured[li]["V"], None) for li in range(nL)}
                    stack_full.append(E.eval_continuation_nll(model, 1024, cont, comp_f)[0])
                    comp_t, _ = E.compact_all_layers(cap.captured, "attn_topk_rms", 8, 120, 112, query_mode="recent")
                    stack_topk.append(E.eval_continuation_nll(model, 1024, cont, comp_t)[0])
                    comp_g, _ = E.compact_all_layers(cap.captured, "rg_pa_nbac85_rms", 8, 120, 112, query_mode="recent")
                    stack_8x.append(E.eval_continuation_nll(model, 1024, cont, comp_g)[0])
                    del cap, comp_f, comp_t, comp_g
            eval_results["orthogonal_stack_gnomon3b_plus_8xKV"] = {
                "gnomon3b_fullKV_cont_ppl": math.exp(float(np.mean(stack_full))),
                "gnomon3b_8x_topk_cont_ppl": math.exp(float(np.mean(stack_topk))),
                "gnomon3b_8x_rg_pa_nbac_cont_ppl": math.exp(float(np.mean(stack_8x))),
            }
            print(f"    [Orthogonal Stack] Gnomon3b+FullKV={eval_results['orthogonal_stack_gnomon3b_plus_8xKV']['gnomon3b_fullKV_cont_ppl']:.3f} | "
                  f"+8xTopK={eval_results['orthogonal_stack_gnomon3b_plus_8xKV']['gnomon3b_8x_topk_cont_ppl']:.3f} | "
                  f"+8xGnomonKV={eval_results['orthogonal_stack_gnomon3b_plus_8xKV']['gnomon3b_8x_rg_pa_nbac_cont_ppl']:.3f}", flush=True)

    # Compute exact size table (Qwen3-4B measured + 27B/32B analytical scaling)
    # Qwen3-4B: 3.63B transformer linear weights + 0.39B tied embed_tokens (151936 * 2560 * 2B = 0.778 GB in bf16)
    lin_params_4b = sum(v["n_params"] for v in sens_table.values())
    embed_bytes_4b = model.model.embed_tokens.weight.numel() * 2  # bf16 tied
    size_estimates = {
        "qwen3_4b_lin_params": lin_params_4b,
        "qwen3_4b_embed_gb_bf16": round(embed_bytes_4b / 1e9, 3),
        "qwen3_4b_bf16_gb": round((lin_params_4b * 2 + embed_bytes_4b) / 1e9, 3),
        "qwen3_4b_3.00bpw_gb_with_g128_meta": round((lin_params_4b * (3.25 / 8.0) + embed_bytes_4b) / 1e9, 3),
        "qwen3_4b_2.50bpw_gb_with_g128_meta": round((lin_params_4b * (2.75 / 8.0) + embed_bytes_4b) / 1e9, 3),
        "qwen_27b_est_bf16_gb": 54.0,
        "qwen_27b_est_3.00bpw_gb_with_g128_meta": round(26.0 * (3.25 / 8.0) + 1.0, 2),  # ~26B linear + ~1GB embed/norms
        "qwen_27b_est_2.50bpw_gb_with_g128_meta": round(26.0 * (2.75 / 8.0) + 1.0, 2),
    }

    out = {
        "preregistration": "PREREGISTRATION_WEIGHT_QUANT_PILOT.md",
        "prereg_sha256": "08011CB5BF297FEF910047952815BD82A99857D30C612E0ECFAFCEF8A5759EF0",
        "model": "Qwen/Qwen3-4B",
        "fisher_summary": fisher_summary,
        "alloc_summaries": {
            "gnomon_mixed_3.00": summarize_alloc(alloc_gnomon_300),
            "naive_mixed_2.50": summarize_alloc(alloc_naive_250),
            "gnomon_mixed_2.50": summarize_alloc(alloc_gnomon_250),
        },
        "eval_results": eval_results,
        "size_estimates": size_estimates,
        "elapsed_s": round(time.perf_counter() - t0, 1),
    }
    out_p = QUANT_DIR / "results_qwen3_4b_weight_quant_pilot.json"
    out_p.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"  [Phase 3 SAVED] {out_p} ({out['elapsed_s']}s)", flush=True)
    return out


def load_qwen3_direct_cuda(model_dir: str):
    """Load Qwen3-4B safetensors straight from NVMe SSD to cuda:0 with ZERO host RAM copy and ZERO accelerate!"""
    p = Path(model_dir)
    cfg = AutoConfig.from_pretrained(model_dir, local_files_only=True)
    cfg._attn_implementation = "sdpa"
    with torch.device("meta"):
        model = AutoModelForCausalLM.from_config(cfg, dtype=torch.bfloat16)

    idx_file = p / "model.safetensors.index.json"
    if idx_file.exists():
        shard_files = sorted(set(json.loads(idx_file.read_text(encoding="utf-8"))["weight_map"].values()))
    else:
        shard_files = ["model.safetensors"]

    sd = {}
    for sf in shard_files:
        sd.update(load_file(str(p / sf), device="cuda:0"))

    missing, unexpected = model.load_state_dict(sd, strict=False, assign=True)
    del sd
    if getattr(cfg, "tie_word_embeddings", True) and "lm_head.weight" in missing:
        model.tie_weights()
        missing = [k for k in missing if k != "lm_head.weight"]
    assert not missing and not unexpected, f"Weight mismatch! missing={missing} unexpected={unexpected}"

    # Re-instantiate non-persistent RoPE buffer cleanly on cuda:0!
    rot_cls = type(model.model.rotary_emb)
    model.model.rotary_emb = rot_cls(cfg, device="cuda:0")
    # Verify ZERO meta tensors remain anywhere in parameters or buffers
    for name, t in list(model.named_parameters()) + list(model.named_buffers()):
        assert t.device.type == "cuda", f"Tensor {name} not on CUDA: {t.device}"
    return model.eval()


def main():
    t_start = time.perf_counter()
    print(f"Loading Qwen/Qwen3-4B straight to CUDA from fast SSD: {MODEL_PATH}", flush=True)
    tok = AutoTokenizer.from_pretrained(MODEL_PATH, local_files_only=True)
    model = load_qwen3_direct_cuda(MODEL_PATH)
    print(
        f"  Loaded in {time.perf_counter()-t_start:.1f}s! VRAM allocated = {torch.cuda.memory_allocated()/1e9:.2f} GB",
        flush=True,
    )
    # 0.1s weight + RoPE sanity check!
    with torch.no_grad():
        chk_ids = tok.encode("The capital of France is", return_tensors="pt").cuda()
        top_tok = tok.decode([int(model(input_ids=chk_ids, use_cache=False).logits[0, -1].argmax().item())])
        print(f"  [Sanity check] 'The capital of France is' -> {top_tok!r}", flush=True)
        assert "Paris" in top_tok, f"Unexpected sanity token: {top_tok!r}"

    test_articles = json.loads(TEST_DOCS_PATH.read_text(encoding="utf-8"))["articles"]
    val_articles = json.loads(VAL_DOCS_PATH.read_text(encoding="utf-8"))["articles"]
    quality_recs = [json.loads(l) for l in QUALITY_PATH.read_text(encoding="utf-8").splitlines()]
    letter_ids = get_letter_token_ids(tok)
    print(f"  MCQ letter token IDs (A/B/C/D): {letter_ids}", flush=True)

    p1_path = HERE / "results_qwen3_4b_wikitext_test.json"
    if p1_path.exists():
        print(f"  [Phase 1 SKIP] Already saved at {p1_path}; rebuilding identical 24 wt_docs...", flush=True)
        wt_docs = []
        for a in test_articles:
            ids = tok.encode(a["text"], add_special_tokens=False)
            if len(ids) >= 1024 + 128:
                wt_docs.append(ids[: 1024 + 128])
                if len(wt_docs) == 24:
                    break
    else:
        wt_docs, _ = run_phase1_wikitext_kv(model, tok, test_articles)

    p2_path = HERE / "results_qwen3_4b_quality_record.json"
    if p2_path.exists():
        print(f"  [Phase 2 SKIP] Already saved at {p2_path}; loading BF16 QuALITY baseline...", flush=True)
        q_res = json.loads(p2_path.read_text(encoding="utf-8"))
    else:
        q_res = run_phase2_quality_record(model, tok, quality_recs, letter_ids)
    _ = run_phase3_weight_quant_pilot(model, tok, wt_docs, val_articles, quality_recs, letter_ids, q_res)
    print(f"\n[ALL 3 PHASES COMPLETE] Total elapsed: {time.perf_counter()-t_start:.1f}s", flush=True)


if __name__ == "__main__":
    main()
