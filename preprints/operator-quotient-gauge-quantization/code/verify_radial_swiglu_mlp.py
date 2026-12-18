"""
verify_radial_swiglu_mlp.py — Exact CPU-only verification of Architectural Design Law A3
(Radial-Block SwiGLU k=8: exact O(k) x GL_k symmetry unlocking GL_k Balanced-Hadamard
inside every MLP block at ZERO extra inference FLOPs!).
"""
import json
import math
import os
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""

import numpy as np
from scipy.linalg import hadamard, eigh


def sym(A):
    return 0.5 * (A + A.T)


def silu(x):
    return x / (1.0 + np.exp(-np.clip(x, -40.0, 40.0)))


def rtn_row(W, bits):
    maxq = float((1 << bits) - 1)
    lo = np.minimum(W.min(axis=1, keepdims=True), 0.0)
    hi = np.maximum(W.max(axis=1, keepdims=True), 0.0)
    sc = np.maximum(hi - lo, 1e-12) / maxq
    zr = np.clip(np.round(-lo / sc), 0.0, maxq)
    q = np.clip(np.round(W / sc + zr), 0.0, maxq)
    return (q - zr) * sc


def balanced_hadamard(P, Q):
    k = P.shape[0]
    evP, VP = eigh(sym(P))
    evP = np.maximum(evP, 1e-10)
    Ph = VP @ np.diag(np.sqrt(evP)) @ VP.T
    Pih = VP @ np.diag(1.0 / np.sqrt(evP)) @ VP.T
    evS, U = eigh(sym(Ph @ sym(Q) @ Ph))
    evS = np.maximum(evS, 1e-10)
    sig = np.sqrt(evS)
    M_bal = np.diag(np.sqrt(sig)) @ U.T @ Pih
    M_bal_inv = Ph @ U @ np.diag(1.0 / np.sqrt(sig))
    Hk = hadamard(k).astype(np.float64) / math.sqrt(k)
    return Hk @ M_bal, M_bal_inv @ Hk.T, sig


def main():
    rng = np.random.default_rng(20261218)
    d_in, d_out, n_blocks, k, T = 64, 64, 16, 8, 512
    d_ff = n_blocks * k  # 128

    X = rng.standard_normal((d_in, T)) / math.sqrt(d_in)
    W_gate = rng.standard_normal((d_ff, d_in)) * 0.4
    W_up = rng.standard_normal((d_ff, d_in)) * 0.4
    W_down = rng.standard_normal((d_out, d_ff)) * 0.4

    # Inject realistic per-block low-Fisher activation outliers inside each 8D block!
    for b in range(n_blocks):
        s, e = b * k, (b + 1) * k
        Ub, _ = np.linalg.qr(rng.standard_normal((k, k)))
        # Mode 0 has 15x larger up-activation energy & 15x smaller down-weight sensitivity
        W_up[s:e, :] = Ub @ np.diag([15.0, 2.0, 1.5, 1.2, 0.8, 0.5, 0.3, 0.2]) @ Ub.T @ W_up[s:e, :]
        W_down[:, s:e] = W_down[:, s:e] @ Ub @ np.diag([1.0 / 15.0, 2.0, 1.5, 1.2, 0.8, 0.5, 0.3, 0.2]) @ Ub.T

    def eval_radial_swiglu(Wg, Wu, Wd, X_in):
        G = Wg @ X_in  # (d_ff, T)
        U = Wu @ X_in  # (d_ff, T)
        G_blk = G.reshape(n_blocks, k, T)
        norms = np.sqrt((G_blk ** 2).mean(axis=1, keepdims=True) + 1e-12)  # (n_blocks, 1, T)
        gates = silu(norms)  # radial scalar per k-block!
        H = (gates * U.reshape(n_blocks, k, T)).reshape(d_ff, T)
        return Wd @ H, H

    Y_true, H_true = eval_radial_swiglu(W_gate, W_up, W_down, X)

    # 1. Verify exact O(k) x GL_k invariance to machine precision!
    Hk = hadamard(k).astype(np.float64) / math.sqrt(k)
    Wg_t, Wu_t, Wd_t = W_gate.copy(), W_up.copy(), W_down.copy()
    Wg_oh, Wu_oh, Wd_oh = W_gate.copy(), W_up.copy(), W_down.copy()
    for b in range(n_blocks):
        s, e = b * k, (b + 1) * k
        # Block covariance of gated activations H_b and downstream Fisher W_down_b^T W_down_b
        Hb = H_true[s:e, :]
        Pb = (Hb @ Hb.T) / T
        Qb = W_down[:, s:e].T @ W_down[:, s:e]
        Mb, Mbi, _ = balanced_hadamard(Pb, Qb)
        Wg_t[s:e, :] = Hk @ W_gate[s:e, :]
        Wu_t[s:e, :] = Mb @ W_up[s:e, :]
        Wd_t[:, s:e] = W_down[:, s:e] @ Mbi

        # Orthogonal block-Hadamard control (O(k) only)
        Wg_oh[s:e, :] = Hk @ W_gate[s:e, :]
        Wu_oh[s:e, :] = Hk @ W_up[s:e, :]
        Wd_oh[:, s:e] = W_down[:, s:e] @ Hk.T

    Y_check, _ = eval_radial_swiglu(Wg_t, Wu_t, Wd_t, X)
    max_inv_err = float(np.max(np.abs(Y_true - Y_check)))

    # 2. Compare 3-bit and 2-bit weight quantization MSE (all 3 MLP matrices!)
    out = {"exact_Ok_x_GLk_max_diff": max_inv_err}
    for bits in (3, 2):
        # Raw basis (GGUF)
        Yr, _ = eval_radial_swiglu(rtn_row(W_gate, bits), rtn_row(W_up, bits), rtn_row(W_down, bits), X)
        # Diagonal-only (AWQ/SmoothQuant on up/down)
        # Optimal diagonal d_j = (Q_jj / P_jj)^(1/4)
        P_diag = np.mean(H_true ** 2, axis=1)
        Q_diag = np.sum(W_down ** 2, axis=0)
        d_opt = (Q_diag / np.maximum(P_diag, 1e-12)) ** 0.25
        Y_awq, _ = eval_radial_swiglu(
            rtn_row(W_gate, bits),
            rtn_row(W_up * d_opt[:, None], bits),
            rtn_row(W_down / d_opt[None, :], bits),
            X,
        )
        # Orthogonal O(k) block-Hadamard (QuaRot)
        Y_oh, _ = eval_radial_swiglu(rtn_row(Wg_oh, bits), rtn_row(Wu_oh, bits), rtn_row(Wd_oh, bits), X)
        # Gnomon O(k) x GL_k Balanced-Hadamard (Design Law A3!)
        Y_gl, _ = eval_radial_swiglu(rtn_row(Wg_t, bits), rtn_row(Wu_t, bits), rtn_row(Wd_t, bits), X)

        m_raw = float(np.mean((Y_true - Yr) ** 2))
        m_awq = float(np.mean((Y_true - Y_awq) ** 2))
        m_oh = float(np.mean((Y_true - Y_oh) ** 2))
        m_gl = float(np.mean((Y_true - Y_gl) ** 2))
        out[f"{bits}bit_all3_MLP_mse"] = {
            "raw_GGUF": round(m_raw, 5),
            "diag_AWQ": round(m_awq, 5),
            "orth_Had_Ok": round(m_oh, 5),
            "gnomon_GLk_BalancedHad": round(m_gl, 5),
            "free_bits_vs_raw": round(0.5 * math.log2(m_raw / m_gl), 3),
            "free_bits_vs_AWQ": round(0.5 * math.log2(m_awq / m_gl), 3),
            "free_bits_vs_OrthHad": round(0.5 * math.log2(m_oh / m_gl), 3),
        }

    Path(__file__).with_name("radial_swiglu_results.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps(out, indent=2))
    assert max_inv_err < 1e-12


if __name__ == "__main__":
    main()
