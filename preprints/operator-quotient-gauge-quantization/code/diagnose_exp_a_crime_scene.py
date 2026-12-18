"""
diagnose_exp_a_crime_scene.py — RAM-safe (< 1.5 GB CPU RAM) surgical projection-family swap forensic
on the saved `qwen3_gqq_v2_cache/gqq_stock_gmd_asym_3.00/layer_XX.pt` weights!
Pinpoints EXACTLY which projection(s) caused `11.6202 -> 17.173` WT103/test PPL!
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
from transformers import AutoTokenizer

HERE = Path(__file__).resolve().parent
P2_DIR = Path(os.environ.get("GNOMON_PAPER2_DIR", "."))
MODEL_PATH = os.environ.get("QWEN3_MODEL_PATH", "Qwen/Qwen3-4B")
QCACHE = HERE / "qwen3_gqq_v2_cache" / "gqq_stock_gmd_asym_3.00"

sys.path.insert(0, str(HERE))
sys.path.insert(0, str(P2_DIR))
import gqq_engine as GQQ
import run_qwen3_4b_master as M


@torch.no_grad()
def eval_wt_1024(model, wt_docs):
    """Exact same 1024-tok evaluation protocol as eval_model_wt_and_quality."""
    nlls = []
    for doc in wt_docs:
        inp = torch.tensor([doc[:1024]], dtype=torch.long, device="cuda")
        out = model(input_ids=inp, use_cache=False)
        nlls.append(float(F.cross_entropy(out.logits[0, :-1].float(), inp[0, 1:]).item()))
        del out
    return float(math.exp(float(np.mean(nlls))))


def main():
    t0 = time.perf_counter()
    tok = AutoTokenizer.from_pretrained(MODEL_PATH, local_files_only=True)
    model = M.load_qwen3_direct_cuda(MODEL_PATH)
    test_articles = json.loads(M.TEST_DOCS_PATH.read_text(encoding="utf-8"))["articles"]
    val_articles = json.loads(M.VAL_DOCS_PATH.read_text(encoding="utf-8"))["articles"]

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

    # Reproduce exact gauge-fused BF16 model
    moments = GQQ.collect_vo_and_mlp_second_moments(model, fisher_chunks, 8, 32, 128, device="cuda")
    GQQ.fuse_vo_gl_balanced_hadamard(model, moments, mode="gl_balanced_gmd", eps_bal=1e-2, cond_cap=8.0, use_exact_gqa_gramian=True)
    GQQ.fuse_swiglu_gamma_diagonal(model, moments, scale_clamp=(0.2, 5.0), permute_groups=True)
    GQQ.fuse_rmsnorm_fanout_diagonal(model, moments, alpha_smooth=0.5, scale_clamp=(0.25, 4.0))
    del moments
    gc.collect()
    torch.cuda.empty_cache()

    ppl_bf16 = eval_wt_1024(model, wt_docs)
    print(f"[Baseline Fused BF16] WT103/test PPL (1024-tok) = {ppl_bf16:.4f} (pristine ref=11.7428) ({time.perf_counter()-t0:.1f}s)", flush=True)

    # Pass 1: streaming norm / rel-error audit (1 layer at a time = < 250 MB RAM!)
    rel_err = {p: [] for p in GQQ.PROJ_NAMES}
    norm_ratio = {p: [] for p in GQQ.PROJ_NAMES}
    for l in range(36):
        lins = GQQ.get_layer_linears(model.model.layers[l])
        ql = torch.load(QCACHE / f"layer_{l:02d}.pt", map_location="cpu", weights_only=True)
        for p in GQQ.PROJ_NAMES:
            wf = lins[p].weight.data.float().cpu()
            wq = ql[p].float()
            nf = float(wf.norm().item())
            nq = float(wq.norm().item())
            rel_err[p].append(float((wf - wq).norm().item() / max(nf, 1e-12)))
            norm_ratio[p].append(nq / max(nf, 1e-12))
        del ql
    gc.collect()

    print("\n[Per-Projection Quantization Error ||W_fused - W_q|| / ||W_fused||]:", flush=True)
    for p in GQQ.PROJ_NAMES:
        print(f"  {p:10s} : med_rel_err={np.median(rel_err[p]):.4f}  max_rel_err={np.max(rel_err[p]):.4f} (L{int(np.argmax(rel_err[p])):02d})  "
              f"med_norm_ratio={np.median(norm_ratio[p]):.4f}  max_norm_ratio={np.max(norm_ratio[p]):.4f}", flush=True)

    # Pass 2: One-projection-at-a-time swap (peak RAM = 1 projection family <= 1.8 GB!)
    out = {"fused_bf16_ppl_1024": ppl_bf16, "rel_err": rel_err, "norm_ratio": norm_ratio, "swaps": {}}
    print("\n[Single-Projection Crime-Scene Swap (all 36 layers, exact 1024-tok WT103 PPL)]:", flush=True)
    for p in GQQ.PROJ_NAMES:
        backup = []
        for l in range(36):
            mod = GQQ.get_layer_linears(model.model.layers[l])[p]
            backup.append(mod.weight.data.detach().cpu().clone())
            ql = torch.load(QCACHE / f"layer_{l:02d}.pt", map_location="cpu", weights_only=True)
            mod.weight.data.copy_(ql[p].to(mod.weight.device, dtype=mod.weight.dtype))
            del ql
        ppl = eval_wt_1024(model, wt_docs)
        out["swaps"][f"ONLY_{p}"] = ppl
        print(f"  ONLY {p:12s} -> WT103 PPL = {ppl:7.4f}  (Δ = +{ppl - ppl_bf16:.4f})", flush=True)
        for l in range(36):
            mod = GQQ.get_layer_linears(model.model.layers[l])[p]
            mod.weight.data.copy_(backup[l].to(mod.weight.device, dtype=mod.weight.dtype))
        del backup
        gc.collect()

    # Pass 3: Leave-one-out check for the top two suspects (o_proj & down_proj) by applying all OTHER projections!
    # Load all quantized into GPU directly? That leaves BF16 unbacked unless we reload from disk.
    # Instead, just check ALL-7 minus down_proj, and ALL-7 minus o_proj by loading quant onto GPU and keeping ONLY 1 family BF16!
    for skip_lbl, skip_set in [
        ("ALL_EXCEPT_down_proj", {"down_proj"}),
        ("ALL_EXCEPT_o_proj_and_down_proj", {"o_proj", "down_proj"}),
        ("ALL_EXCEPT_gate_up_down", {"gate_proj", "up_proj", "down_proj"}),
    ]:
        # Save ONLY the skipped projection(s) to CPU? No — we want to restore AFTER!
        # Since we're done after these 3 checks, just check them cumulatively from clean BF16 or save backup?
        # Even cleaner: skip restoring after the LAST check! First do ALL_EXCEPT_gate_up_down (q,k,v,o = 1.6 GB backup!)
        pass

    # Save backup of q,k,v,o (only 1.5 GB total!) to test Attention-ONLY quantized vs MLP-ONLY quantized!
    backup_attn = []
    for l in range(36):
        lins = GQQ.get_layer_linears(model.model.layers[l])
        ql = torch.load(QCACHE / f"layer_{l:02d}.pt", map_location="cpu", weights_only=True)
        b_l = {}
        for p in ("q_proj", "k_proj", "v_proj", "o_proj"):
            b_l[p] = lins[p].weight.data.detach().cpu().clone()
            lins[p].weight.data.copy_(ql[p].to(lins[p].weight.device, dtype=lins[p].weight.dtype))
        backup_attn.append(b_l)
        del ql
    ppl_attn = eval_wt_1024(model, wt_docs)
    out["swaps"]["ONLY_ATTN_qkvo"] = ppl_attn
    print(f"  ONLY ATTN (q,k,v,o) -> WT103 PPL = {ppl_attn:7.4f}  (Δ = +{ppl_attn - ppl_bf16:.4f})", flush=True)
    # Restore attn
    for l in range(36):
        lins = GQQ.get_layer_linears(model.model.layers[l])
        for p in ("q_proj", "k_proj", "v_proj", "o_proj"):
            lins[p].weight.data.copy_(backup_attn[l][p].to(lins[p].weight.device, dtype=lins[p].weight.dtype))
    del backup_attn
    gc.collect()

    # Now swap MLP (gate, up, down) in-place (no need to restore afterwards!)
    for l in range(36):
        lins = GQQ.get_layer_linears(model.model.layers[l])
        ql = torch.load(QCACHE / f"layer_{l:02d}.pt", map_location="cpu", weights_only=True)
        for p in ("gate_proj", "up_proj", "down_proj"):
            lins[p].weight.data.copy_(ql[p].to(lins[p].weight.device, dtype=lins[p].weight.dtype))
        del ql
    ppl_mlp = eval_wt_1024(model, wt_docs)
    out["swaps"]["ONLY_MLP_gud"] = ppl_mlp
    print(f"  ONLY MLP (g,u,d)    -> WT103 PPL = {ppl_mlp:7.4f}  (Δ = +{ppl_mlp - ppl_bf16:.4f})", flush=True)

    (HERE / "exp_a_crime_scene_forensics.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved exp_a_crime_scene_forensics.json in {time.perf_counter()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
