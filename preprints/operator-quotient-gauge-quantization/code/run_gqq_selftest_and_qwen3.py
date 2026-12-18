"""
run_gqq_selftest_and_qwen3.py (v2 — v2 Audited) — End-to-End Verification &
Preregistered Runner for Gnomon Operator-Quotient Quantization (GQQ v2) and Coupled
Operator-Aware EB-GQA on Qwen3ForCausalLM.

Modes:
  --mode selftest-cpu : Pure CPU end-to-end test on authentic HuggingFace `Qwen3ForCausalLM`
                        (4 layers, 8Q/2KV GQA, head_dim=32, hidden_size=160 = 20*8 [Paley H_20 x H_8!],
                         intermediate_size=512, QK-Norm, RoPE, SwiGLU, tied embeddings).
                        Verifies:
                          1. Exact zero-FLOP forward invariance for Track 1 (`stock_gguf_safe`, 100% TIED lm_head:
                             V-O Balanced-GMD + SwiGLU Pi*D + RMSNorm fan-out) AND Track 2 (`custom_runtime`:
                             + non-symmetric Paley H_20 x H_8 residual gauge).
                          2. Exact PyTorch Theorem L1/Q.2 2D Kron-GPTQ identity + Mechanism 1 zero-cost
                             mode-constrained scale refitting (with FP16 scale round-trip!).
                          3. Full 3-bit & 2-bit unseen-test KL/MSE ablation ladder (including V-first -> O-asym!).
                          4. L06-style paired vs K-FAC chi_pair diagnostic + Coupled EB-GQA SDPA arms
                             (shared PA-AM vs coupled EB-GQA vs single_delete vs value_freeze!).
  --mode exp-b-qwen3  : Preregistered Exp B + Amendment 1 on real `Qwen/Qwen3-4B` (GPU-guarded >= 10.2 GB).
  --mode exp-a-qwen3  : Preregistered Exp A + Amendment 1 (Phase 0/1 L06 chi_pair forensics +
                        Stock-GGUF-safe tied-head GQQ v2 with Balanced-GMD + V-first->O-asym +
                        L06 zero-cost scale refit) on real `Qwen/Qwen3-4B` (GPU-guarded >= 10.2 GB).
"""
import argparse
import copy
import gc
import json
import math
import os
import sys
import time
from pathlib import Path

import numpy as np
import torch
import torch.nn.functional as F

HERE = Path(__file__).resolve().parent
P2_DIR = Path(os.environ.get("GNOMON_PAPER2_DIR", "."))
QUANT_DIR = Path(os.environ.get("GNOMON_PILOT_DIR", "."))
MODEL_PATH = os.environ.get("QWEN3_MODEL_PATH", "Qwen/Qwen3-4B")

sys.path.insert(0, str(HERE))
import gqq_engine as GQQ  # noqa: E402


def require_free_gpu(min_free_gb: float = 10.2):
    assert torch.cuda.is_available(), "CUDA not available"
    free_b, total_b = torch.cuda.mem_get_info()
    free_gb = free_b / 1e9
    total_gb = total_b / 1e9
    print(f"[GPU Guard] Free VRAM: {free_gb:.2f} / {total_gb:.2f} GB (required >= {min_free_gb:.2f} GB)", flush=True)
    if free_gb < min_free_gb:
        raise RuntimeError(
            f"GPU BUSY (only {free_gb:.2f} GB free < {min_free_gb:.2f} GB). "
            "Refusing to launch so external GPU process is never disturbed!"
        )


def build_realistic_mini_qwen3(seed: int = 20261218):
    """Authentic HuggingFace Qwen3ForCausalLM mirroring Qwen3-4B (d=160=20*8, 8Q/2KV, QK-Norm, RoPE, SwiGLU, tied)."""
    from transformers import Qwen3Config, Qwen3ForCausalLM

    torch.manual_seed(seed)
    cfg = Qwen3Config(
        vocab_size=256,
        hidden_size=160,
        intermediate_size=512,
        num_hidden_layers=4,
        num_attention_heads=8,
        num_key_value_heads=2,
        head_dim=32,
        rms_norm_eps=1e-6,
        rope_theta=1000000.0,
        tie_word_embeddings=True,
        hidden_act="silu",
        attention_bias=False,
    )
    model = Qwen3ForCausalLM(cfg).float().eval()

    with torch.no_grad():
        for layer in model.model.layers:
            lins = GQQ.get_layer_linears(layer)
            layer.input_layernorm.weight.data.uniform_(0.6, 1.8)
            layer.post_attention_layernorm.weight.data.uniform_(0.6, 1.8)
            for h in range(2):
                U_h, _ = torch.linalg.qr(torch.randn(32, 32))
                s_v = torch.tensor([14.0, 11.0] + [1.0] * 14 + [0.25] * 16)
                s_o = torch.tensor([1.0 / 14.0, 1.0 / 11.0] + [1.0] * 14 + [0.25] * 16)
                Mv = U_h @ torch.diag(s_v) @ U_h.T
                Mo = U_h @ torch.diag(s_o) @ U_h.T
                r0 = h * 32
                lins["v_proj"].weight.data[r0 : r0 + 32, :] = Mv @ lins["v_proj"].weight.data[r0 : r0 + 32, :]
                for r in range(4):
                    c0 = (h * 4 + r) * 32
                    lins["o_proj"].weight.data[:, c0 : c0 + 32] = lins["o_proj"].weight.data[:, c0 : c0 + 32] @ Mo
            d_mlp = torch.exp(torch.randn(512) * 1.1)
            lins["up_proj"].weight.data.mul_(d_mlp[:, None])
            lins["down_proj"].weight.data.div_(d_mlp[None, :])
        model.model.norm.weight.data.uniform_(0.7, 1.6)
    return model


def quantize_mini_qwen3_all_layers(
    model_orig,
    cal_chunks: list,
    bits: int,
    method: str,
    group_size: int = 32,
):
    """
    Sequential layer-by-layer quantization of mini-Qwen3 comparing:
      - 'rtn'                : Raw per-group RTN
      - 'pa_gptq_1d'         : Raw 1D PA-GPTQ (our real Qwen3-4B baseline!)
      - 'stock_gqq_had'      : Track 1 Stock-GGUF-safe (100% TIED lm_head!): V-O Balanced-Hadamard +
                               SwiGLU Pi*D + RMSNorm fan-out + 1D PA-GPTQ
      - 'stock_gqq_gmd_asym' : Track 1 Stock-GGUF-safe (100% TIED lm_head!): V-O Balanced-GMD (Q.8) +
                               SwiGLU Pi*D + RMSNorm fan-out + Theorem L1 Asymmetric PA 2D Kron-GPTQ
                               (V-first -> O-asymmetric + block-Gamma) + Mechanism 1 scale refit on down_proj!
      - 'custom_gqq_paley'   : Track 2 Custom-runtime: + Paley H_20 x H_8 residual gauge +
                               Theorem L1 Asymmetric PA 2D Kron-GPTQ (block-Gamma)!
    """
    m = copy.deepcopy(model_orig).float().eval()
    fuse_meta = {}
    G_o_list, G_down_list = None, None

    if method in ("stock_gqq_had", "stock_gqq_gmd_asym", "custom_gqq_paley"):
        moments = GQQ.collect_vo_and_mlp_second_moments(m, cal_chunks, 2, 8, 32, device="cpu")
        vo_mode = "gl_balanced_hadamard" if method == "stock_gqq_had" else "gl_balanced_gmd"
        fuse_meta["vo"] = GQQ.fuse_vo_gl_balanced_hadamard(m, moments, mode=vo_mode, eps_bal=1e-2, cond_cap=16.0, use_exact_gqa_gramian=True)
        fuse_meta["swiglu"] = GQQ.fuse_swiglu_gamma_diagonal(m, moments, scale_clamp=(0.15, 6.5), permute_groups=True)
        fuse_meta["fanout"] = GQQ.fuse_rmsnorm_fanout_diagonal(m, moments, alpha_smooth=0.5, scale_clamp=(0.3, 3.3))
        G_o_list = [moments["G_o"][l].float() for l in range(4)]
        G_down_list = [moments["G_down"][l].float() for l in range(4)]
        if method == "custom_gqq_paley":
            fuse_meta["resid"] = GQQ.fuse_residual_ortho_gauge(m, allow_untie_lm_head=True)
            R_res, _ = GQQ.make_flat_hadamard_or_householder(160, device="cpu", dtype=torch.float64)
            G_o_list = [(R_res @ moments["G_o"][l].double() @ R_res.T).float() for l in range(4)]
            G_down_list = [(R_res @ moments["G_down"][l].double() @ R_res.T).float() for l in range(4)]

    # Keep exact gauge-fused teacher copy for Theorem L1 asymmetric targets Y_teach!
    m_teach = copy.deepcopy(m).eval()
    num_layers = len(m.model.layers)
    pos_cal = torch.arange(cal_chunks[0].shape[1]).unsqueeze(0)
    with torch.no_grad():
        emb0 = torch.cat([m.model.embed_tokens(c) for c in cal_chunks], dim=0)
        cos_sin = m.model.rotary_emb(emb0[:1], pos_cal)
    X_teach = emb0.clone()
    X_stud = emb0.clone()

    use_asym = method in ("stock_gqq_gmd_asym", "custom_gqq_paley")
    use_2d = method in ("stock_gqq_gmd_asym", "custom_gqq_paley")
    use_refit = method in ("stock_gqq_gmd_asym", "custom_gqq_paley")

    with torch.no_grad():
        for l in range(num_layers):
            layer_t = m_teach.model.layers[l]
            layer_s = m.model.layers[l]
            lins_t = GQQ.get_layer_linears(layer_t)
            lins_s = GQQ.get_layer_linears(layer_s)

            # Collect teacher pre-linear inputs for every projection in layer l
            t_in = {p: [] for p in GQQ.PROJ_NAMES}
            ht = []
            for p, mod in lins_t.items():
                def mk_t(pn):
                    def _hk(m_, inp, out):
                        t_in[pn].append(inp[0].detach().reshape(-1, m_.in_features).float())
                    return _hk
                ht.append(mod.register_forward_hook(mk_t(p)))
            next_t = []
            for ci in range(X_teach.shape[0]):
                yt = layer_t(X_teach[ci : ci + 1], position_ids=pos_cal, position_embeddings=cos_sin, use_cache=False)
                next_t.append(yt[0] if isinstance(yt, tuple) else yt)
            for h in ht:
                h.remove()
            X_teach = torch.cat(next_t, dim=0)
            t_in = {p: torch.cat(v, dim=0) for p, v in t_in.items()}

            def run_student_capture(projs_capture):
                s_in = {p: [] for p in projs_capture}
                hs = []
                for p in projs_capture:
                    mod = lins_s[p]
                    def mk_s(pn):
                        def _hk(m_, inp, out):
                            s_in[pn].append(inp[0].detach().reshape(-1, m_.in_features).float())
                        return _hk
                    hs.append(mod.register_forward_hook(mk_s(p)))
                for ci in range(X_stud.shape[0]):
                    _ = layer_s(X_stud[ci : ci + 1], position_ids=pos_cal, position_embeddings=cos_sin, use_cache=False)
                for h in hs:
                    h.remove()
                return {p: torch.cat(v, dim=0) for p, v in s_in.items()}

            def quant_one(p, X_s_mat):
                mod = lins_s[p]
                W0 = mod.weight.data.float()
                N_tok = X_s_mat.shape[0]
                H_s = (X_s_mat.T @ X_s_mat) / max(N_tok, 1)
                if method == "rtn":
                    sc, zr = GQQ.compute_group_params(W0, bits, group_size=group_size, mse_grid=True)
                    maxq = float((1 << bits) - 1)
                    Wg = W0.view(W0.shape[0], W0.shape[1] // group_size, group_size)
                    q = torch.round(Wg / sc.unsqueeze(-1) + zr.unsqueeze(-1)).clamp(0.0, maxq)
                    Q_deq = ((q - zr.unsqueeze(-1)) * sc.unsqueeze(-1)).view_as(W0)
                else:
                    G_cross = None
                    if use_asym:
                        Y_t = t_in[p] @ W0.T  # (N, d_out)
                        res_t = Y_t - (X_s_mat @ W0.T)  # (N, d_out)
                        G_cross = (res_t.T @ X_s_mat) / max(N_tok, 1)
                    Gamma_use = None
                    if use_2d and p == "o_proj":
                        Gamma_use = G_o_list[l]
                    elif use_2d and p == "down_proj":
                        Gamma_use = G_down_list[l]
                    U_refit = None
                    if use_refit and p == "down_proj":
                        # Top-2 input eigenvectors of H_s for zero-cost mode-constrained scale refit!
                        _, ev_H = torch.linalg.eigh(0.5 * (H_s + H_s.T))
                        U_refit = ev_H[:, -2:].contiguous()
                    Q_deq, _ = GQQ.gptq_2d_kronecker_quantize_matrix(
                        W0, H_s, Gamma_use, bits=bits, group_size=group_size,
                        alpha_h=0.05, alpha_g=0.15, actorder=True, col_block=32,
                        gamma_block_size=16, mse_grid=True,
                        G_cross=G_cross, eta_asym=(0.5 if use_asym else 0.0),
                        mode_refit_U_r=U_refit,
                    )
                mod.weight.data.copy_(Q_deq.to(mod.weight.dtype))

            # Stage 1: Q, K, V (V-first -> O-asymmetric per Audit §VII!)
            s_qkv = run_student_capture(("q_proj", "k_proj", "v_proj"))
            for p in ("q_proj", "k_proj", "v_proj"):
                quant_one(p, s_qkv[p])
            # Stage 2: O sees REAL quantized Q/K/V attention outputs!
            s_o = run_student_capture(("o_proj",))
            quant_one("o_proj", s_o["o_proj"])
            # Stage 3: gate, up see REAL quantized attention output!
            s_gu = run_student_capture(("gate_proj", "up_proj"))
            for p in ("gate_proj", "up_proj"):
                quant_one(p, s_gu[p])
            # Stage 4: down sees REAL quantized gate*up!
            s_d = run_student_capture(("down_proj",))
            quant_one("down_proj", s_d["down_proj"])

            # Advance student hidden states
            next_s = []
            for ci in range(X_stud.shape[0]):
                ys = layer_s(X_stud[ci : ci + 1], position_ids=pos_cal, position_embeddings=cos_sin, use_cache=False)
                next_s.append(ys[0] if isinstance(ys, tuple) else ys)
            X_stud = torch.cat(next_s, dim=0)

    return m, fuse_meta


def run_selftest_cpu():
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    print("=== [SELFTEST-CPU v2 — v2 Audit Hardened] Authentic HuggingFace Qwen3ForCausalLM ===", flush=True)
    model_orig = build_realistic_mini_qwen3(seed=20261218)

    torch.manual_seed(99)
    cal_chunks = [torch.randint(0, 256, (1, 64), dtype=torch.long) for _ in range(10)]
    test_chunks = [torch.randint(0, 256, (1, 64), dtype=torch.long) for _ in range(10)]
    with torch.no_grad():
        ref_logits = model_orig(input_ids=test_chunks[0], use_cache=False).logits.float()

    # 1A. Track 1 (`stock_gguf_safe`): 100% TIED lm_head invariance check!
    m_stock = copy.deepcopy(model_orig)
    moments = GQQ.collect_vo_and_mlp_second_moments(m_stock, cal_chunks, 2, 8, 32, device="cpu")
    vo_gmd = GQQ.fuse_vo_gl_balanced_hadamard(m_stock, moments, mode="gl_balanced_gmd", eps_bal=1e-2, cond_cap=16.0, use_exact_gqa_gramian=True)
    with torch.no_grad():
        diff_vo_gmd = float((ref_logits - m_stock(input_ids=test_chunks[0], use_cache=False).logits.float()).abs().max().item())

    sw_perm = GQQ.fuse_swiglu_gamma_diagonal(m_stock, moments, scale_clamp=(0.15, 6.5), permute_groups=True)
    with torch.no_grad():
        diff_sw_perm = float((ref_logits - m_stock(input_ids=test_chunks[0], use_cache=False).logits.float()).abs().max().item())

    fan_diag = GQQ.fuse_rmsnorm_fanout_diagonal(m_stock, moments, alpha_smooth=0.5, scale_clamp=(0.3, 3.3))
    with torch.no_grad():
        diff_stock_all = float((ref_logits - m_stock(input_ids=test_chunks[0], use_cache=False).logits.float()).abs().max().item())
    still_tied = m_stock.lm_head.weight.data_ptr() == m_stock.model.embed_tokens.weight.data_ptr()

    # 1B. Track 2 (`custom_runtime`): + Exact non-symmetric Paley H_20 x H_8 residual gauge!
    m_custom = copy.deepcopy(m_stock)
    res_paley = GQQ.fuse_residual_ortho_gauge(m_custom, allow_untie_lm_head=True)
    with torch.no_grad():
        diff_custom_paley = float((ref_logits - m_custom(input_ids=test_chunks[0], use_cache=False).logits.float()).abs().max().item())

    print(f"  [Check 1 — Zero-FLOP Invariance on Qwen3ForCausalLM (d=160 = 20*8)]:")
    print(f"    Track 1 (Stock-GGUF, TIED={still_tied}):")
    print(f"      V-O Balanced-GMD (Q.8 + exact Q_v) : max|Δ|={diff_vo_gmd:.2e}  (Bures med={vo_gmd['median_bures_ratio_raw']:.2f}x, comp_gain={vo_gmd['median_realized_comp_gain']:.2f}x)")
    print(f"      + SwiGLU Perm Pi + Gamma-Diag      : max|Δ|={diff_sw_perm:.2e}  (gain={sw_perm['median_swiglu_diag_gain_ratio']:.2f}x)")
    print(f"      + RMSNorm Fan-Out Diag (65% params): max|Δ|={diff_stock_all:.2e}  (attn_cond={fan_diag['median_attn_fanout_cond']:.2f}, mlp_cond={fan_diag['median_mlp_fanout_cond']:.2f})")
    print(f"    Track 2 (Custom, {res_paley['residual_ortho']}, extra_params={res_paley['untied_extra_params']}):")
    print(f"      + Flat Paley Residual Gauge        : max|Δ|={diff_custom_paley:.2e}")
    assert still_tied, "Track 1 accidentally untied lm_head!"
    assert max(diff_vo_gmd, diff_sw_perm, diff_stock_all, diff_custom_paley) < 1e-4

    # 2. Check L1/Q.2 exact 2D identity + Mechanism 1 Zero-Cost Mode-Constrained Scale Refit!
    W_chk = torch.randn(48, 64) * 0.1
    Ah, Ag = torch.randn(64, 64), torch.randn(48, 48)
    H_chk = Ah @ Ah.T / 64 + 0.05 * torch.eye(64)
    G_chk = Ag @ Ag.T / 48 + 0.05 * torch.eye(48)
    Q_chk, st_chk = GQQ.gptq_2d_kronecker_quantize_matrix(
        W_chk, H_chk, G_chk, bits=3, group_size=32, alpha_h=0.0, alpha_g=0.0, actorder=False,
        col_block=16, row_block=16, gamma_block_size=None, mse_grid=False
    )
    H_u = H_chk + 1e-3 * torch.diag(H_chk).mean() * torch.eye(64)
    G_u = G_chk + 1e-3 * torch.diag(G_chk).mean() * torch.eye(48)
    E_c = W_chk - Q_chk
    true_loss = float(torch.trace(G_u @ E_c @ H_u @ E_c.T).item())
    rel_err_2d = abs(true_loss - st_chk["schur_loss"]) / max(abs(true_loss), 1e-12)

    # Check Mechanism 1 scale refit on 128 x 512 (16 groups of 32, r=2 modes)
    W_rf = torch.randn(128, 512) * 0.05
    U_rf, _ = torch.linalg.qr(torch.randn(512, 2))
    sc_r, zr_r = GQQ.compute_group_params(W_rf, bits=3, group_size=32, mse_grid=True)
    qi_r = torch.round(W_rf.view(128, 16, 32) / sc_r.unsqueeze(-1) + zr_r.unsqueeze(-1)).clamp(0.0, 7.0)
    _, _, rf_st = GQQ.mode_constrained_scale_refit(W_rf, qi_r, sc_r, zr_r, U_rf, fp16_scales=True)
    print(f"  [Check 2 — Theorem L1/Q.2 & Mechanism 1]:")
    print(f"    2D Kron-GPTQ Exact Schur Identity rel_err = {rel_err_2d:.2e}")
    print(f"    Zero-Cost FP16 Mode Scale Refit (r=2, G=16): err {rf_st['subspace_err_before']:.5f} -> {rf_st['subspace_err_after']:.6f} ({rf_st.get('subspace_err_reduction_x', 1.0):.1f}x drop, bulk={rf_st['bulk_fro_ratio']:.3f}x)")
    assert rel_err_2d < 1e-5 and rf_st["accepted"]

    # 3. Check Paired vs K-FAC Forensic Diagnostic chi_pair (Audit §VI.1)
    W_l0 = model_orig.model.layers[0].mlp.down_proj.weight.data.float()
    sc0, zr0 = GQQ.compute_group_params(W_l0, bits=3, group_size=32, mse_grid=True)
    q0 = ((torch.round(W_l0.view(160, 16, 32) / sc0.unsqueeze(-1) + zr0.unsqueeze(-1)).clamp(0, 7) - zr0.unsqueeze(-1)) * sc0.unsqueeze(-1)).view_as(W_l0)
    chi_diag = GQQ.compute_paired_vs_kfac_diagnostic(model_orig, 0, "down_proj", W_l0 - q0, cal_chunks[:4], device="cpu")
    print(f"  [Check 3 — Paired vs K-FAC Diagnostic]: L00.down_proj chi_pair={chi_diag['chi_pair']:.3f} (D_paired={chi_diag['D_paired']:.2e}, D_kfac={chi_diag['D_kfac']:.2e})")

    # 4. End-to-End 3-bit & 2-bit Unseen-Test Ablation Ladder (FAST with batched block-Gamma!)
    ref_logits_all = [model_orig(input_ids=c, use_cache=False).logits.detach().float() for c in test_chunks]
    bench = {
        "invariance_max_logit_diff": {
            "stock_vo_gmd": diff_vo_gmd,
            "stock_vo_swiglu_perm": diff_sw_perm,
            "stock_all_tied": diff_stock_all,
            "stock_lm_head_still_tied": still_tied,
            "custom_paley_resid": diff_custom_paley,
            "custom_paley_label": res_paley["residual_ortho"],
        },
        "pyt_2d_kron_rel_err": rel_err_2d,
        "mode_constrained_scale_refit_fp16": rf_st,
        "paired_vs_kfac_L00": chi_diag,
    }
    for bits in (3, 2):
        row = {}
        for meth in ("rtn", "pa_gptq_1d", "stock_gqq_had", "stock_gqq_gmd_asym", "custom_gqq_paley"):
            t_m = time.perf_counter()
            mq, _ = quantize_mini_qwen3_all_layers(model_orig, cal_chunks, bits=bits, method=meth, group_size=32)
            kl_sum, mse_sum, n_t = 0.0, 0.0, 0
            with torch.no_grad():
                for c, lr in zip(test_chunks, ref_logits_all):
                    lq = mq(input_ids=c, use_cache=False).logits.float()
                    pr = F.softmax(lr, dim=-1)
                    kl_sum += float((pr * (F.log_softmax(lr, dim=-1) - F.log_softmax(lq, dim=-1))).sum().item())
                    mse_sum += float(((lr - lq) ** 2).mean().item())
                    n_t += lr.shape[1]
            row[meth] = {
                "kl_div_per_tok": round(kl_sum / n_t, 6),
                "logit_mse": round(mse_sum / len(test_chunks), 6),
                "elapsed_s": round(time.perf_counter() - t_m, 2),
            }
        bench[f"{bits}bit_unseen_test"] = row
        print(f"  [Check 4 — {bits}-bit Qwen3ForCausalLM Unseen Test (KL / Logit-MSE)]:")
        for meth, vals in row.items():
            print(f"    {meth:20s}: KL={vals['kl_div_per_tok']:.6f}  MSE={vals['logit_mse']:.6f}  ({vals['elapsed_s']:.1f}s)")

    # 5. Check Coupled EB-GQA SDPA Hook (all 4 v2 arms: shared vs coupled vs single_delete vs value_freeze!)
    sys.path.insert(0, str(P2_DIR))
    import e2e_kv_engine as KV

    seq = torch.randint(0, 256, (1, 160), dtype=torch.long)
    pref, cont = seq[:, :128], seq[:, 128:]
    with torch.no_grad():
        logits_full = model_orig(input_ids=seq, use_cache=False).logits[0, 128:-1, :].float()
    with KV.CaptureAllLayersSDPA(4, 2, offload_cpu=False) as cap:
        _ = model_orig(input_ids=pref, use_cache=False)

    kv_arms = {}
    for arm_name, cfg_arm in [
        ("shared_pa_am", None),
        ("eb_gqa_coupled_rms", {"score_mode": "rms", "coupled": True, "value_freeze": False}),
        ("eb_gqa_single_delete", {"score_mode": "single_delete", "coupled": True, "value_freeze": False}),
        ("eb_gqa_value_freeze", {"score_mode": "rms", "coupled": True, "value_freeze": True}),
    ]:
        comp = {}
        for l in range(4):
            ent = cap.captured[l]
            Q_l, K_l, V_l, sc = ent["Q"].float(), ent["K"].float() * ent["scale"], ent["V"].float(), ent["scale"]
            Kl_out, Vl_out, bl_out = [], [], []
            for h in range(2):
                Q_grp = Q_l[h * 4 : (h + 1) * 4, 96:128, :]
                Kh, Vh = K_l[h], V_l[h]
                Km, Vm = Kh[4:96], Vh[4:96]
                if cfg_arm is None:
                    Ks, Vs, bs = KV._pa_am_head(Km, Vm, Q_grp.reshape(-1, 32), 16, score_mode="rms")
                    Kl_out.append(torch.cat([Kh[:4], Ks, Kh[96:]], dim=0) / sc)
                    Vl_out.append(torch.cat([Vh[:4], Vs, Vh[96:]], dim=0))
                    bl_out.append(torch.cat([torch.zeros(4), bs, torch.zeros(32)], dim=0))
                else:
                    Ke, Ve, be = GQQ.eb_gqa_pa_am_head(Km, Vm, Q_grp, 16, **cfg_arm)
                    Kl_out.append(torch.cat([Kh[:4], Ke, Kh[96:]], dim=0) / sc)
                    Vl_out.append(torch.cat([Vh[:4], Ve, Vh[96:]], dim=0))
                    bl_out.append(torch.cat([torch.zeros(4, 4), be, torch.zeros(4, 32)], dim=1))
            comp[l] = (torch.stack(Kl_out, 0), torch.stack(Vl_out, 0),
                       torch.stack(bl_out, 0) if cfg_arm is None else torch.cat(bl_out, 0))
        pos_c = torch.arange(128, 160).unsqueeze(0)
        with torch.no_grad(), GQQ.InjectPerHeadBetaCacheSDPA(comp):
            l_arm = model_orig(input_ids=cont, position_ids=pos_c, use_cache=False).logits[0, :-1, :].float()
        kv_arms[arm_name] = round(float(((logits_full - l_arm) ** 2).mean().item()), 6)
    bench["kv_hook_check"] = kv_arms
    print(f"  [Check 5 — Coupled EB-GQA SDPA Hook (Logit-MSE)]: {kv_arms}")

    out_p = HERE / "selftest_mini_qwen3_results.json"
    out_p.write_text(json.dumps(bench, indent=2), encoding="utf-8")
    print(f"Saved {out_p} — ALL v2 V2-AUDITED MINI-QWEN3 SELF-TESTS PASSED!", flush=True)


def run_exp_b_qwen3():
    """Preregistered Exp B + Amendment 1 on real Qwen/Qwen3-4B (GPU-guarded >= 10.2 GB)."""
    require_free_gpu(min_free_gb=10.2)
    sys.path.insert(0, str(P2_DIR))
    import e2e_kv_engine as KV
    import run_qwen3_4b_master as M
    from transformers import AutoTokenizer
    from scipy.stats import wilcoxon

    t0 = time.perf_counter()
    print("=== [EXP B v2] Coupled Operator-Aware EB-GQA on Qwen/Qwen3-4B ===", flush=True)
    tok = AutoTokenizer.from_pretrained(MODEL_PATH, local_files_only=True)
    model = M.load_qwen3_direct_cuda(MODEL_PATH)
    test_articles = json.loads(M.TEST_DOCS_PATH.read_text(encoding="utf-8"))["articles"]
    quality_recs = [json.loads(l) for l in M.QUALITY_PATH.read_text(encoding="utf-8").splitlines()]
    letter_ids = M.get_letter_token_ids(tok)

    wt_docs = []
    for a in test_articles:
        ids = tok.encode(a["text"], add_special_tokens=False)
        if len(ids) >= 1024 + 128:
            wt_docs.append(ids[: 1024 + 128])
            if len(wt_docs) == 24:
                break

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
            with KV.CaptureAllLayersSDPA(36, 8, offload_cpu=True) as cap:
                _ = model(input_ids=pref, use_cache=False)
            for nm, sm, vf in ARMS:
                comp_eb, _ = compact_eb_all_layers(cap.captured, 8, 120, mid_slots, query_mode="recent", score_mode=sm, value_freeze=vf)
                with GQQ.InjectPerHeadBetaCacheSDPA(comp_eb):
                    out = model(input_ids=cont, position_ids=torch.arange(1024, 1152, device="cuda").unsqueeze(0), use_cache=False)
                    nlls_arms[nm].append(float(F.cross_entropy(out.logits[0, :-1].float(), cont[0, 1:]).item()))
                del comp_eb
            comp_c, _ = KV.compact_all_layers(cap.captured, "pa_am_rms", 8, 120, ctrl_slots, query_mode="recent", offload_out=True)
            nll_c, _ = KV.eval_continuation_nll(model, 1024, cont, comp_c)
            nlls_ctrl.append(nll_c)
            del cap, comp_c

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
        print(f"  [WT103 {ratio_name}] { {nm: wt_out[ratio_name]['arms'][nm]['ppl'] for nm, _, _ in ARMS} } | PA-AM={wt_out[ratio_name]['pa_am_rms_base_ppl']:.3f} | TopK={wt_out[ratio_name]['attn_topk_rms_base_ppl']:.3f}", flush=True)

    q_out = {}
    for regime in ("context_prefill", "recent"):
        q_out[regime] = {}
        for rname, frac in (("10x", 0.10), ("20x", 0.05)):
            ok_arms = {nm: [] for nm, _, _ in ARMS}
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
            print(f"  [QuALITY {regime} {rname}] { {nm: q_out[regime][rname]['arms'][nm]['acc_pct'] for nm, _, _ in ARMS} }", flush=True)

    res = {"preregistration": "PREREGISTRATION_GQQ_AND_GQA_EB.md (Amendment 1)", "wikitext103": wt_out, "quality": q_out, "elapsed_s": round(time.perf_counter() - t0, 1)}
    (HERE / "results_exp_b_eb_gqa_qwen3_4b.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"Saved results_exp_b_eb_gqa_qwen3_4b.json in {res['elapsed_s']}s!", flush=True)


def run_exp_a_qwen3():
    """
    Preregistered Exp A + Amendment 1 (Track 1: 100% Stock-GGUF & TIED-lm_head safe!) on Qwen/Qwen3-4B:
      Phase 0/1: Exact L06.down_proj paired vs K-FAC chi_pair forensics + exact zero-FLOP BF16 invariance
      Phase 2: Exact 3.000 bpw Stock-GGUF GQQ v2 (ZERO untied lm_head bytes!):
        - `gqq_stock_had_3.00`      : V-O Balanced-Hadamard + SwiGLU Pi*D + RMSNorm fan-out + 1D PA-GPTQ
        - `gqq_stock_gmd_asym_3.00` : V-O Balanced-GMD (Q.8) + SwiGLU Pi*D + RMSNorm fan-out +
                                      Theorem L1 Asymmetric PA 2D Kron-GPTQ (V-first->O-asym, block-Gamma=32) +
                                      L06 Mechanism 1 zero-cost FP16 scale refit!
    """
    require_free_gpu(min_free_gb=10.2)
    sys.path.insert(0, str(P2_DIR))
    sys.path.insert(0, str(QUANT_DIR))
    import run_qwen3_4b_master as M
    from transformers import AutoTokenizer

    t0 = time.perf_counter()
    print("=== [EXP A v2 — Stock-GGUF Tied-Head Track] GQQ v2 on Qwen/Qwen3-4B ===", flush=True)
    tok = AutoTokenizer.from_pretrained(MODEL_PATH, local_files_only=True)
    model = M.load_qwen3_direct_cuda(MODEL_PATH)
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

    # Phase 0/1: L06.down_proj exact paired vs K-FAC chi_pair forensic diagnostic!
    print("  [Phase 1] Running L06.down_proj paired vs K-FAC chi_pair forensic check...", flush=True)
    W_l06 = model.model.layers[6].mlp.down_proj.weight.data.float()
    sc6, zr6 = GQQ.compute_group_params(W_l06, bits=3, group_size=128, mse_grid=True)
    q6 = ((torch.round(W_l06.view(2560, 76, 128) / sc6.unsqueeze(-1) + zr6.unsqueeze(-1)).clamp(0, 7) - zr6.unsqueeze(-1)) * sc6.unsqueeze(-1)).view_as(W_l06)
    l06_forensics = GQQ.compute_paired_vs_kfac_diagnostic(model, 6, "down_proj", W_l06 - q6, fisher_chunks, device="cuda")
    del W_l06, sc6, zr6, q6
    print(f"    [L06 Forensics] chi_pair={l06_forensics['chi_pair']:.4f} | max|x|={l06_forensics['max_abs_x']:.1f} | "
          f"D_paired={l06_forensics['D_paired']:.3e} | D_kfac={l06_forensics['D_kfac']:.3e}", flush=True)

    # Save pristine BF16 snapshot reference check on doc 0
    chk_ids = torch.tensor([wt_docs[0][:256]], dtype=torch.long, device="cuda")
    with torch.no_grad():
        ref_chk_logits = model(input_ids=chk_ids, use_cache=False).logits.float().cpu()

    print("  [Phase 2] Collecting exact V-O (288 heads, exact cross-head Q_v) & MLP/RMSNorm moments...", flush=True)
    moments = GQQ.collect_vo_and_mlp_second_moments(model, fisher_chunks, 8, 32, 128, device="cuda")

    # Fuse Stock-GGUF-safe gauges (100% TIED lm_head, ZERO untying!):
    vo_sum = GQQ.fuse_vo_gl_balanced_hadamard(model, moments, mode="gl_balanced_gmd", eps_bal=1e-2, cond_cap=8.0, use_exact_gqa_gramian=True)
    sw_sum = GQQ.fuse_swiglu_gamma_diagonal(model, moments, scale_clamp=(0.2, 5.0), permute_groups=True)
    fan_sum = GQQ.fuse_rmsnorm_fanout_diagonal(model, moments, alpha_smooth=0.5, scale_clamp=(0.25, 4.0))
    still_tied = model.lm_head.weight.data_ptr() == model.model.embed_tokens.weight.data_ptr()
    with torch.no_grad():
        fused_logits = model(input_ids=chk_ids, use_cache=False).logits.float().cpu()
    inv_max = float((ref_chk_logits - fused_logits).abs().max().item())
    inv_mean = float((ref_chk_logits - fused_logits).abs().mean().item())
    print(f"  [Stock-GGUF Gauges Fused | TIED={still_tied}] VO Bures={vo_sum['median_bures_ratio_raw']:.2f}x "
          f"(comp_gain={vo_sum['median_realized_comp_gain']:.2f}x) | SwiGLU={sw_sum['median_swiglu_diag_gain_ratio']:.2f}x | "
          f"BF16 inv mean|Δ|={inv_mean:.4f}, max|Δ|={inv_max:.4f}", flush=True)
    assert still_tied
    with torch.no_grad():
        fused_nlls = []
        for doc in wt_docs:
            inp = torch.tensor([doc], dtype=torch.long, device="cuda")
            out_f = model(input_ids=inp, use_cache=False)
            fused_nlls.append(float(F.cross_entropy(out_f.logits[0, :-1].float(), inp[0, 1:]).item()))
        bf16_fused_wt_ppl = float(math.exp(float(np.mean(fused_nlls))))
    print(f"  [Pre-Quant Fused BF16 Sanity] WT103/test PPL = {bf16_fused_wt_ppl:.4f} (pristine BF16 ref = 11.7428)", flush=True)

    G_o_cpu = [moments["G_o"][l].float().cpu() if moments["G_o"][l].device.type != "cpu" or moments["G_o"][l].dtype != torch.float32 else moments["G_o"][l] for l in range(36)]
    G_down_cpu = [moments["G_down"][l].float().cpu() if moments["G_down"][l].device.type != "cpu" or moments["G_down"][l].dtype != torch.float32 else moments["G_down"][l] for l in range(36)]
    del moments
    gc.collect()
    torch.cuda.empty_cache()

    # Sequential Theorem L1 Asymmetric PA 2D Kron-GPTQ (V-first -> O-asym + block-Gamma=32 + L06 scale refit!)
    qcache = HERE / "qwen3_gqq_v2_cache" / "gqq_stock_gmd_asym_3.00"
    qcache.mkdir(parents=True, exist_ok=True)
    with torch.no_grad():
        emb0 = torch.cat([model.model.embed_tokens(c.cuda()).cpu() for c in gptq_chunks], dim=0)
        pos_cal = torch.arange(512, device="cuda").unsqueeze(0)
        cos_sin = model.model.rotary_emb(emb0[:1].cuda(), pos_cal)
    X_teach = emb0.clone()
    X_stud = emb0.clone()
    del emb0

    l06_refit_stats = None
    with torch.no_grad():
        for l in range(36):
            layer = model.model.layers[l]
            lins = GQQ.get_layer_linears(layer)
            orig_W = {p: mod.weight.data.detach().cpu().clone() for p, mod in lins.items()}

            # 1. Capture teacher linear inputs (on pristine gauge-fused layer l) & advance X_teach
            t_in = {p: [] for p in GQQ.PROJ_NAMES}
            ht = []
            for p, mod in lins.items():
                def mk_t(pn):
                    def _hk(m_, inp, out):
                        t_in[pn].append(inp[0].detach().reshape(-1, m_.in_features).cpu())
                    return _hk
                ht.append(mod.register_forward_hook(mk_t(p)))
            for ci in range(X_teach.shape[0]):
                xt = X_teach[ci : ci + 1].cuda()
                yt = layer(xt, position_ids=pos_cal, position_embeddings=cos_sin, use_cache=False)
                X_teach[ci : ci + 1].copy_((yt[0] if isinstance(yt, tuple) else yt).cpu())
            for h in ht:
                h.remove()

            def quant_stage(projs):
                H_map = {p: torch.zeros((lins[p].in_features, lins[p].in_features), device="cuda", dtype=torch.float32) for p in projs}
                C_map = {p: torch.zeros((lins[p].out_features, lins[p].in_features), device="cuda", dtype=torch.float32) for p in projs}
                n_tok = {p: 0 for p in projs}
                chunk_idx = [0]
                hs = []
                for p in projs:
                    def mk_s(pn):
                        def _hk(m_, inp, out):
                            xs = inp[0].detach().reshape(-1, m_.in_features).float()
                            xt_c = t_in[pn][chunk_idx[0]].to(device="cuda", dtype=torch.float32)
                            W0_c = orig_W[pn].to(device="cuda", dtype=torch.float32)
                            H_map[pn].addmm_(xs.T, xs)
                            res = (xt_c - xs) @ W0_c.T
                            C_map[pn].addmm_(res.T, xs)
                            n_tok[pn] += xs.shape[0]
                        return _hk
                    hs.append(lins[p].register_forward_hook(mk_s(p)))
                for ci in range(X_stud.shape[0]):
                    chunk_idx[0] = ci
                    _ = layer(X_stud[ci : ci + 1].cuda(), position_ids=pos_cal, position_embeddings=cos_sin, use_cache=False)
                for h in hs:
                    h.remove()

                packed_part = {}
                for p in projs:
                    H_p = H_map.pop(p)
                    H_p.div_(max(n_tok[p], 1))
                    C_p = C_map.pop(p)
                    C_p.div_(max(n_tok[p], 1))
                    U_rf = None
                    if l == 6 and p == "down_proj":
                        torch.cuda.empty_cache()
                        _, ev_H = torch.linalg.eigh(0.5 * (H_p + H_p.T))
                        U_rf = ev_H[:, -4:].contiguous()
                        del ev_H
                        torch.cuda.empty_cache()
                    G_p = G_o_cpu[l].cuda() if p == "o_proj" else (G_down_cpu[l].cuda() if p == "down_proj" else None)
                    Q_deq, st_p = GQQ.gptq_2d_kronecker_quantize_matrix(
                        orig_W[p].cuda(), H_p, G_p, bits=3, group_size=128,
                        alpha_h=0.05, alpha_g=0.15, actorder=True, col_block=128,
                        gamma_block_size=32, mse_grid=True,
                        G_cross=C_p, eta_asym=0.5, mode_refit_U_r=U_rf,
                    )
                    if l == 6 and p == "down_proj":
                        nonlocal l06_refit_stats
                        l06_refit_stats = st_p.get("mode_refit")
                    lins[p].weight.data.copy_(Q_deq.to(lins[p].weight.dtype))
                    packed_part[p] = Q_deq.to(torch.bfloat16).cpu()
                    del H_p, C_p, G_p, Q_deq, U_rf
                return packed_part

            pl = {}
            pl.update(quant_stage(("q_proj", "k_proj", "v_proj")))
            pl.update(quant_stage(("o_proj",)))
            pl.update(quant_stage(("gate_proj", "up_proj")))
            pl.update(quant_stage(("down_proj",)))
            torch.save(pl, qcache / f"layer_{l:02d}.pt")
            G_o_cpu[l] = None
            G_down_cpu[l] = None
            del pl, t_in, orig_W

            # Advance student hidden states through quantized layer l
            for ci in range(X_stud.shape[0]):
                ys = layer(X_stud[ci : ci + 1].cuda(), position_ids=pos_cal, position_embeddings=cos_sin, use_cache=False)
                X_stud[ci : ci + 1].copy_((ys[0] if isinstance(ys, tuple) else ys).cpu())
            torch.cuda.empty_cache()
            if (l + 1) % 3 == 0 or l == 0:
                pk_gb = torch.cuda.max_memory_allocated() / 1e9
                print(f"    Layer {l+1:02d}/36 done ({time.perf_counter()-t0:.1f}s | peak_vram={pk_gb:.2f} GB)", flush=True)

    del X_teach, X_stud
    gc.collect()
    torch.cuda.empty_cache()

    ev = M.eval_model_wt_and_quality(model, tok, wt_docs, quality_recs, letter_ids, "gqq_stock_gmd_asym_3.00")
    res = {
        "preregistration": "PREREGISTRATION_GQQ_AND_GQA_EB.md (Amendment 1 — Stock-GGUF Tied-Head Track)",
        "l06_forensics": l06_forensics,
        "l06_mode_refit": l06_refit_stats,
        "vo_gauge_summary": vo_sum,
        "swiglu_gauge_summary": sw_sum,
        "rmsnorm_fanout_summary": fan_sum,
        "lm_head_still_tied": still_tied,
        "bf16_invariance": {"mean_abs_logit_diff": inv_mean, "max_abs_logit_diff": inv_max, "fused_wt103_ppl": round(bf16_fused_wt_ppl, 4)},
        "eval_results": {"gqq_stock_gmd_asym_3.00": ev},
        "elapsed_s": round(time.perf_counter() - t0, 1),
    }
    (HERE / "results_exp_a_gqq_v2_qwen3_4b.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"Saved results_exp_a_gqq_v2_qwen3_4b.json in {res['elapsed_s']}s!", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["selftest-cpu", "exp-b-qwen3", "exp-a-qwen3"], default="selftest-cpu")
    args = ap.parse_args()
    if args.mode == "selftest-cpu":
        run_selftest_cpu()
    elif args.mode == "exp-b-qwen3":
        run_exp_b_qwen3()
    elif args.mode == "exp-a-qwen3":
        run_exp_a_qwen3()


if __name__ == "__main__":
    main()
