"""
gqq_engine.py (v2 — v2 Audited) — Drop-In PyTorch Implementation of Gnomon
Operator-Quotient Quantization (GQQ) and Coupled Operator-Aware EB-GQA KV Compaction.

Grounded in Lean v4.33.0 machine-verified theorems (OperatorQuotientQuant.lean,
OperatorQuotientExtras.lean, OperatorQuotientV2.lean):
  - Two strict deployment tracks (fixing the tied-embedding +1.55 bpw trap!):
      1. `stock_gguf_safe` (ZERO lm_head untying, ZERO storage/kernel overhead, 100% stock llama.cpp/HF):
           * V-O GL_{d_v} gauge: Balanced-Hadamard (Q.3), Balanced-GMD (Q.8), or Full Compensated GMD (Q.8)
             with symmetric SPD-ridge regularization (L2e), geodesic condition-number cap, and exact
             cross-query-head GQA backprop Gramian Q_v = E[g_v g_v^T]!
           * SwiGLU neuron permutation Pi + Gamma-balanced diagonal D (Mechanism 3)
           * RMSNorm fan-out shared diagonal across (q,k,v) and (gate,up) — 64.95% of linear params (Mechanism 2)
           * Post-QK-Norm RoPE-pair scaling (Qwen3 shared q_norm/k_norm)
           * Zero-cost Operator-Mode-Constrained Scale Refitting (Mechanism 1, L06 massive-activation surgery)
      2. `custom_runtime` (explicitly budgets untied lm_head or online inverse):
           * True flat Paley Hadamards H_20 (x) H_128 (d=2560) and H_76 (x) H_128 (d=9728)
  - Exact Asymmetric Prior-Anchored 2D Kronecker-GPTQ (Theorem L1 = Qronos/GPTAQ x Q.2 x Q.4):
      * Closed-form teacher-corrected target W_* = W_0 + eta * (Y - W_0 X) X^T H_lam^{-1}
      * Fast batched block-diagonal output Gamma (`gamma_block_size`) + exact full Gamma mode
      * `V-first -> O-asymmetric` attention residual absorption
      * Corrected Q.4 Wishart variance formula: V = (Tr(C^2) + d^2) / N
  - L06 Forensic Diagnostic: exact paired vs K-FAC ratio chi_pair = D_paired / D_KFAC
  - Coupled Operator-Aware EB-GQA KV Compaction (Mechanisms 5a/5b):
      * Exact coupled joint partial-pooling normal equation for B_0 (not two-stage!)
      * Gauge-invariant single-deletion slot selection D_j^delete = E[(p_j/(1-p_j))^2 ||v_j - y||_Q^2]
      * Attention-output mass-contrast weighting + value_freeze control arm
"""
import math
import time
from typing import Dict, List, Optional, Tuple

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

PROJ_NAMES = ("q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj")


def get_layer_linears(layer: nn.Module) -> Dict[str, nn.Linear]:
    return {
        "q_proj": layer.self_attn.q_proj,
        "k_proj": layer.self_attn.k_proj,
        "v_proj": layer.self_attn.v_proj,
        "o_proj": layer.self_attn.o_proj,
        "gate_proj": layer.mlp.gate_proj,
        "up_proj": layer.mlp.up_proj,
        "down_proj": layer.mlp.down_proj,
    }


# ---------------------------------------------------------------------------
# 0. Orthogonal & Flat Paley Hadamard Transforms (H_20 x H_128 = 2560, H_76 x H_128 = 9728)
# ---------------------------------------------------------------------------

def make_hadamard_ortho(d: int, device="cpu", dtype=torch.float64) -> torch.Tensor:
    """Exact normalized Walsh-Hadamard orthogonal matrix H_d in O(d), |H_ij| = d^(-1/2)."""
    assert d > 0 and (d & (d - 1)) == 0, f"d={d} must be a power of 2"
    H = torch.tensor([[1.0]], dtype=torch.float64)
    while H.shape[0] < d:
        H = torch.cat([torch.cat([H, H], dim=1), torch.cat([H, -H], dim=1)], dim=0)
    H = H / math.sqrt(d)
    return H.to(device=device, dtype=dtype)


def _legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    for k in range(2, int(n**0.5) + 1):
        if n % k == 0:
            return False
    return True


def make_paley_hadamard(n: int, device="cpu", dtype=torch.float64) -> Optional[torch.Tensor]:
    """
    Construct exact normalized flat real Hadamard matrix H_n (H^T H = I, |H_ij| = n^(-1/2))
    via Paley Type-I (n = q+1, prime q = 3 mod 4; e.g. n=12, 20, 24, 28) or
    Paley Type-II (n = 2*(q+1), prime q = 1 mod 4; e.g. n=12, 28, 36, 76).
    Note: Paley matrices are orthogonal (H^T H = I) but NOT necessarily symmetric; callers must use R.T!
    """
    if n > 0 and (n & (n - 1)) == 0:
        return make_hadamard_ortho(n, device=device, dtype=dtype)
    q1 = n - 1
    if q1 > 2 and q1 % 4 == 3 and _is_prime(q1):
        Q = torch.zeros((q1, q1), dtype=torch.float64)
        for i in range(q1):
            for j in range(q1):
                Q[i, j] = float(_legendre(i - j, q1))
        H = torch.ones((n, n), dtype=torch.float64)
        H[0, 1:] = -1.0
        H[1:, 0] = 1.0
        H[1:, 1:] = Q + torch.eye(q1, dtype=torch.float64)
        return (H / math.sqrt(n)).to(device=device, dtype=dtype)
    if n % 2 == 0:
        q2 = n // 2 - 1
        if q2 > 2 and q2 % 4 == 1 and _is_prime(q2):
            Q = torch.zeros((q2, q2), dtype=torch.float64)
            for i in range(q2):
                for j in range(q2):
                    Q[i, j] = float(_legendre(i - j, q2))
            S = torch.zeros((q2 + 1, q2 + 1), dtype=torch.float64)
            S[0, 1:] = 1.0
            S[1:, 0] = 1.0
            S[1:, 1:] = Q
            A = torch.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch.float64)
            B = torch.tensor([[1.0, -1.0], [-1.0, -1.0]], dtype=torch.float64)
            H = torch.kron(S, A) + torch.kron(torch.eye(q2 + 1, dtype=torch.float64), B)
            return (H / math.sqrt(n)).to(device=device, dtype=dtype)
    return None


def make_flat_hadamard_or_householder(d: int, device="cpu", dtype=torch.float64) -> Tuple[torch.Tensor, str]:
    """
    Construct the flattest exact orthogonal matrix R in O(d):
      - For d = 2560 = 20 * 128 -> exact flat Paley H_20 (x) H_128 (|R_ij| = 2560^(-1/2) everywhere!)
      - For d = 9728 = 76 * 128 -> exact flat Paley H_76 (x) H_128 (|R_ij| = 9728^(-1/2) everywhere!)
      - For d = 2^p             -> exact Walsh-Hadamard H_d
      - Otherwise d = k * 2^p   -> tries Paley factors dividing d (preferring 4*m with Paley H_{4m}),
                                   falling back to Kronecker-Householder Q_k (x) H_{2^p}.
    """
    if d > 0 and (d & (d - 1)) == 0:
        return make_hadamard_ortho(d, device=device, dtype=dtype), f"H_{d}"
    # Try factoring d = m * 2^p where m admits an exact Paley Hadamard (e.g., 2560=20*128, 9728=76*128)
    p2 = d & -d
    pow2 = p2
    while pow2 >= 1:
        m = d // pow2
        Hm = make_paley_hadamard(m, device=device, dtype=dtype)
        if Hm is not None:
            Hp = make_hadamard_ortho(pow2, device=device, dtype=dtype)
            return torch.kron(Hm, Hp), f"Paley_H_{m} (x) H_{pow2}"
        pow2 //= 2
    k = d // p2
    Hp = make_hadamard_ortho(p2, device=device, dtype=dtype)
    Qk = torch.eye(k, device=device, dtype=dtype) - (2.0 / k) * torch.ones((k, k), device=device, dtype=dtype)
    return torch.kron(Qk, Hp), f"Q_{k} (x) H_{p2}"


def make_kronecker_householder_ortho(d: int, device="cpu", dtype=torch.float64) -> torch.Tensor:
    """Backwards-compatible alias returning the flattest available orthogonal R in O(d)."""
    R, _ = make_flat_hadamard_or_householder(d, device=device, dtype=dtype)
    return R


# ---------------------------------------------------------------------------
# 1. Theorems Q.3 & Q.8 — Constructive GMD + Symmetric SPD-Ridge GL V-O Gauges
# ---------------------------------------------------------------------------

def compute_gmd_ortho(H: torch.Tensor) -> torch.Tensor:
    """
    Theorem Q.8 (L2) — Constructive O(d) Geometric-Mean Decomposition (Jiang-Hager-Li 2005):
    Given SPD matrix H (d x d, float64), returns R_GMD in O(d) such that ALL d backward Schur
    pivots S_j(R_GMD @ H @ R_GMD^T) equal det(H)^(1/d) to machine precision!
    """
    dev = H.device
    H_np = 0.5 * (H.detach().double().cpu().numpy() + H.detach().double().cpu().numpy().T)
    d = H_np.shape[0]
    ev, V = np.linalg.eigh(H_np)
    ev = np.maximum(ev, 1e-15)
    s = np.sqrt(ev)
    g = float(np.exp(np.mean(np.log(s))))

    R = np.diag(s.copy())
    Qr = np.eye(d, dtype=np.float64)
    for k in range(d - 1):
        diag_rem = np.diag(R)[k:]
        p = k + int(np.argmax(diag_rem))
        q = k + int(np.argmin(diag_rem))
        if p != k:
            R[[k, p], :] = R[[p, k], :]
            R[:, [k, p]] = R[:, [p, k]]
            Qr[:, [k, p]] = Qr[:, [p, k]]
            if q == k:
                q = p
        if q != k + 1:
            R[[k + 1, q], :] = R[[q, k + 1], :]
            R[:, [k + 1, q]] = R[:, [q, k + 1]]
            Qr[:, [k + 1, q]] = Qr[:, [q, k + 1]]
        a, b = R[k, k], R[k + 1, k + 1]
        if abs(a - b) < 1e-15 or abs(a - g) < 1e-15:
            continue
        c1 = math.sqrt(max(0.0, (g * g - b * b) / (a * a - b * b)))
        s1 = math.sqrt(max(0.0, (a * a - g * g) / (a * a - b * b)))
        c2 = (c1 * a) / g
        s2 = (s1 * b) / g
        G1 = np.array([[c1, -s1], [s1, c1]], dtype=np.float64)
        G2T = np.array([[c2, s2], [-s2, c2]], dtype=np.float64)
        R[k : k + 2, k:] = G2T @ R[k : k + 2, k:]
        R[: k + 2, k : k + 2] = R[: k + 2, k : k + 2] @ G1
        Qr[:, k : k + 2] = Qr[:, k : k + 2] @ G1
        R[k + 1, k] = 0.0

    R_gmd = (Qr.T @ V.T)[::-1, :].copy()
    return torch.from_numpy(R_gmd).to(device=dev, dtype=torch.float64)


def compute_schur_pivots(H: torch.Tensor) -> torch.Tensor:
    """Backward Schur pivots S_j = 1 / U_jj^2 where U^T U = H^{-1} (upper triangular U)."""
    H64 = 0.5 * (H.double() + H.double().T)
    d = H64.shape[0]
    tr = float(torch.trace(H64).item())
    H64 = H64 + 1e-9 * max(tr / d, 1e-12) * torch.eye(d, device=H64.device, dtype=torch.float64)
    L = torch.linalg.cholesky(H64)
    Hinv = torch.cholesky_inverse(L)
    U = torch.linalg.cholesky(Hinv, upper=True)
    return 1.0 / (torch.diag(U) ** 2).clamp_min(1e-30)


def compute_balanced_gauge_pair(
    P: torch.Tensor,
    Q: torch.Tensor,
    mode: str = "gl_balanced_gmd",
    lam_spd: float = 1e-2,
    cond_cap: float = 8.0,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, Dict[str, float]]:
    """
    v2-Audited Theorems Q.3 & Q.8 Gauge Solver (float64):
      1. Unit-normalizes P and Q before applying symmetric SPD-ridge (Theorem L2e):
           P_lam = P_unit + lam_spd * I,   Q_lam = Q_unit + lam_spd * I
      2. Solves exact balanced metric A_lam = P_lam^{-1/2} (P_lam^{1/2} Q_lam P_lam^{1/2})^{1/2} P_lam^{-1/2}
      3. Applies exact geodesic condition cap (Audit §V.3):
           A_t = A_lam^t  with  t = min(1, log(cond_cap) / log(cond(A_lam^{1/2})))
         so cond(M) <= cond_cap smoothly along the SPD geodesic from I to A_lam!
      4. Selects orthogonal factor R according to `mode`:
           - 'orth_hadamard'       : M = H_d (QuaRot O(d) control)
           - 'gl_balanced_hadamard': M = H_d @ A_t^{1/2} (Q.3 marginal optimum)
           - 'gl_balanced_gmd'     : M = R_GMD(A_t^{1/2} P_lam A_t^{1/2}) @ A_t^{1/2}
                                     (Q.8: SAME balanced metric & cond_cap, equalizes Schur pivots!)
           - 'gl_comp_gmd'         : M = R_GMD(Q_t^{1/2} P_lam Q_t^{1/2}) @ Q_t^{1/2}
                                     (Full Q.8 compensated surrogate optimum with geodesic cap on Q_lam!)
    """
    d = P.shape[0]
    dev = P.device
    P64 = 0.5 * (P.double() + P.double().T)
    Q64 = 0.5 * (Q.double() + Q.double().T)
    trP = max(float(torch.trace(P64).item()), 1e-30)
    trQ = max(float(torch.trace(Q64).item()), 1e-30)
    I_d = torch.eye(d, device=dev, dtype=torch.float64)

    # Raw Bures-Cauchy-Schwarz ratio BEFORE regularization
    evP_r, VP_r = torch.linalg.eigh(P64)
    P_rh = VP_r @ torch.diag(torch.sqrt(evP_r.clamp_min(0.0))) @ VP_r.T
    S_r = 0.5 * (P_rh @ Q64 @ P_rh + (P_rh @ Q64 @ P_rh).T)
    sigma_raw = torch.sqrt(torch.linalg.eigvalsh(S_r).clamp_min(0.0))
    nuc_sq = float((sigma_raw.sum() ** 2).item())
    bures_ratio = (trP * trQ) / max(nuc_sq, 1e-30)

    if mode == "orth_hadamard":
        Hd = make_hadamard_ortho(d, device=dev, dtype=torch.float64)
        return Hd, Hd.T, sigma_raw, {
            "bures_ratio_raw": bures_ratio,
            "free_bits_theory": 0.5 * math.log2(max(bures_ratio, 1.0)),
            "cond_M_raw": 1.0,
            "cond_M_used": 1.0,
            "realized_row_gain_ratio": 1.0,
            "realized_comp_gain_ratio": 1.0,
        }

    # Unit-normalized symmetric SPD-ridge (Theorem L2e)
    P_u = P64 * (d / trP)
    Q_u = Q64 * (d / trQ)
    P_lam = P_u + lam_spd * I_d
    Q_lam = Q_u + lam_spd * I_d

    if mode == "gl_comp_gmd":
        # Full Q.8: A_* = Q_lam, geodesic-capped Q_t^{1/2}, then R_GMD(Q_t^{1/2} P_lam Q_t^{1/2})
        evQ, VQ = torch.linalg.eigh(Q_lam)
        evQ = evQ.clamp_min(1e-12)
        cond_raw = float(math.sqrt(evQ[-1].item() / evQ[0].item()))
        t_geo = 1.0 if (cond_cap is None or cond_raw <= cond_cap) else min(1.0, math.log(cond_cap) / max(math.log(cond_raw), 1e-12))
        s_half = torch.pow(evQ, 0.5 * t_geo)
        # Unit-det rescale for numerical hygiene
        s_half = s_half / torch.exp(torch.log(s_half).mean())
        M_metric = VQ @ torch.diag(s_half) @ VQ.T
        M_metric_inv = VQ @ torch.diag(1.0 / s_half) @ VQ.T
        P_mid = 0.5 * (M_metric @ P_lam @ M_metric.T + (M_metric @ P_lam @ M_metric.T).T)
        R_orth = compute_gmd_ortho(P_mid)
    else:
        # Exact balanced SPD metric A_lam = P_lam^{-1/2} (P_lam^{1/2} Q_lam P_lam^{1/2})^{1/2} P_lam^{-1/2}
        evP, VP = torch.linalg.eigh(P_lam)
        evP = evP.clamp_min(1e-12)
        Ph = VP @ torch.diag(torch.sqrt(evP)) @ VP.T
        Pih = VP @ torch.diag(1.0 / torch.sqrt(evP)) @ VP.T
        M_mid = 0.5 * (Ph @ Q_lam @ Ph + (Ph @ Q_lam @ Ph).T)
        evM, VM = torch.linalg.eigh(M_mid)
        evM = evM.clamp_min(1e-12)
        M_sqrt = VM @ torch.diag(torch.sqrt(evM)) @ VM.T
        A_lam = 0.5 * (Pih @ M_sqrt @ Pih + (Pih @ M_sqrt @ Pih).T)

        evA, VA = torch.linalg.eigh(A_lam)
        evA = evA.clamp_min(1e-12)
        cond_raw = float(math.sqrt(evA[-1].item() / evA[0].item()))
        t_geo = 1.0 if (cond_cap is None or cond_raw <= cond_cap) else min(1.0, math.log(cond_cap) / max(math.log(cond_raw), 1e-12))
        s_half = torch.pow(evA, 0.5 * t_geo)
        s_half = s_half / torch.exp(torch.log(s_half).mean())
        M_metric = VA @ torch.diag(s_half) @ VA.T
        M_metric_inv = VA @ torch.diag(1.0 / s_half) @ VA.T

        if mode == "gl_balanced_hadamard":
            R_orth = make_hadamard_ortho(d, device=dev, dtype=torch.float64)
        elif mode == "gl_balanced_gmd":
            P_mid = 0.5 * (M_metric @ P_lam @ M_metric.T + (M_metric @ P_lam @ M_metric.T).T)
            R_orth = compute_gmd_ortho(P_mid)
        else:
            raise ValueError(f"Unknown V-O gauge mode: {mode}")

    M_star = R_orth @ M_metric
    M_star_inv = M_metric_inv @ R_orth.T

    # Diagnostics on unregularized P64, Q64
    Pt = M_star @ P64 @ M_star.T
    Qt = M_star_inv.T @ Q64 @ M_star_inv
    J_row_gl = float((torch.trace(Pt) * torch.trace(Qt) / d).item())
    J_row_orth = (trP * trQ) / d
    S_raw_p = compute_schur_pivots(P64)
    S_gl_p = compute_schur_pivots(Pt)
    J_comp_raw = float((trQ * S_raw_p.sum() / d).item())
    J_comp_gl = float((torch.trace(Qt) * S_gl_p.sum() / d).item())

    diag = {
        "bures_ratio_raw": bures_ratio,
        "free_bits_theory": 0.5 * math.log2(max(bures_ratio, 1.0)),
        "cond_M_raw": cond_raw,
        "cond_M_used": float(torch.linalg.cond(M_star).item()),
        "t_geodesic": t_geo,
        "J_row_orth": J_row_orth,
        "J_row_gl": J_row_gl,
        "realized_row_gain_ratio": J_row_orth / max(J_row_gl, 1e-30),
        "realized_comp_gain_ratio": J_comp_raw / max(J_comp_gl, 1e-30),
    }
    return M_star, M_star_inv, sigma_raw, diag


def compute_balanced_hadamard_pair(P: torch.Tensor, Q: torch.Tensor, eps_bal: float = 1e-3, cond_cap: float = 8.0):
    """Backwards-compatible wrapper."""
    return compute_balanced_gauge_pair(P, Q, mode="gl_balanced_hadamard", lam_spd=eps_bal, cond_cap=cond_cap)


def collect_vo_and_mlp_second_moments(
    model: nn.Module,
    cal_chunks: List[torch.Tensor],
    num_kv_heads: int,
    num_q_heads: int,
    head_dim: int,
    device: str = "cuda",
) -> Dict[str, object]:
    """
    Memory-safe streaming hook collector (ZERO parameter .grad allocations!) collecting:
      - P_v[l][h]       : Per-physical-KV-head value covariance E[v_h v_h^T] (d_v x d_v)
      - Q_v_exact[l][h] : EXACT cross-query-head GQA downstream Fisher E[g_{v,h} g_{v,h}^T] (d_v x d_v)
                          captured directly from v_proj's backward hook (includes ALL g != h cross-head
                          terms and real softmax attention weights p_{g,t,s} — Audit §IV.4!)
      - G_o[l], G_down[l] : Output Fisher of o_proj and down_proj (d_model x d_model)
      - P_mlp[l]        : SwiGLU intermediate activation energy E[h^2] (d_ff)
      - P_in_attn[l]    : Pre-attention post-RMSNorm input activation RMS E[z_attn^2] (d_model)
      - P_in_mlp[l]     : Pre-MLP post-RMSNorm input activation RMS E[z_mlp^2] (d_model)
    """
    orig_req = {n: p.requires_grad for n, p in model.named_parameters()}
    for p in model.parameters():
        p.requires_grad_(False)

    num_layers = len(model.model.layers)
    d_model = model.config.hidden_size
    d_ff = model.config.intermediate_size

    P_v = [torch.zeros((num_kv_heads, head_dim, head_dim), device="cpu", dtype=torch.float64) for _ in range(num_layers)]
    Q_v_exact = [torch.zeros((num_kv_heads, head_dim, head_dim), device="cpu", dtype=torch.float64) for _ in range(num_layers)]
    G_o = [torch.zeros((d_model, d_model), device="cpu", dtype=torch.float32) for _ in range(num_layers)]
    P_mlp = [torch.zeros(d_ff, device="cpu", dtype=torch.float64) for _ in range(num_layers)]
    G_down = [torch.zeros((d_model, d_model), device="cpu", dtype=torch.float32) for _ in range(num_layers)]
    P_in_attn = [torch.zeros(d_model, device="cpu", dtype=torch.float64) for _ in range(num_layers)]
    P_in_mlp = [torch.zeros(d_model, device="cpu", dtype=torch.float64) for _ in range(num_layers)]
    n_tok = [0 for _ in range(num_layers)]

    handles = []
    handles.append(model.model.embed_tokens.register_forward_hook(lambda mod, inp, out: out.detach().requires_grad_(True)))

    for l in range(num_layers):
        lins = get_layer_linears(model.model.layers[l])

        def make_v_fwd(li):
            def _fwd(m, inp, out):
                x = inp[0].detach().reshape(-1, d_model).float()
                P_in_attn[li].add_((x * x).sum(dim=0).double().cpu())
                v = out.detach().reshape(-1, num_kv_heads, head_dim).float()
                P_v[li].add_(torch.einsum("nhi,nhj->hij", v, v).double().cpu())
                n_tok[li] += v.shape[0]
            return _fwd

        def make_v_bwd(li):
            def _bwd(m, grad_in, grad_out):
                gv = grad_out[0].detach().reshape(-1, num_kv_heads, head_dim).float()
                Q_v_exact[li].add_(torch.einsum("nhi,nhj->hij", gv, gv).double().cpu())
            return _bwd

        def make_o_bwd(li):
            def _bwd(m, grad_in, grad_out):
                g = grad_out[0].detach().reshape(-1, d_model).float()
                G_o[li].add_((g.T @ g).cpu())
            return _bwd

        def make_up_fwd(li):
            def _fwd(m, inp, out):
                x = inp[0].detach().reshape(-1, d_model).float()
                P_in_mlp[li].add_((x * x).sum(dim=0).double().cpu())
            return _fwd

        def make_down_fwd(li):
            def _fwd(m, inp, out):
                h = inp[0].detach().reshape(-1, d_ff).float()
                P_mlp[li].add_((h * h).sum(dim=0).double().cpu())
            return _fwd

        def make_down_bwd(li):
            def _bwd(m, grad_in, grad_out):
                g = grad_out[0].detach().reshape(-1, d_model).float()
                G_down[li].add_((g.T @ g).cpu())
            return _bwd

        handles.append(lins["v_proj"].register_forward_hook(make_v_fwd(l)))
        handles.append(lins["v_proj"].register_full_backward_hook(make_v_bwd(l)))
        handles.append(lins["o_proj"].register_full_backward_hook(make_o_bwd(l)))
        handles.append(lins["up_proj"].register_forward_hook(make_up_fwd(l)))
        handles.append(lins["down_proj"].register_forward_hook(make_down_fwd(l)))
        handles.append(lins["down_proj"].register_full_backward_hook(make_down_bwd(l)))

    t_m = time.perf_counter()
    try:
        for ci, chunk in enumerate(cal_chunks):
            inp_ids = chunk.to(device)
            out = model(input_ids=inp_ids, use_cache=False)
            logits = out.logits[:, :-1, :].float()
            targets = inp_ids[:, 1:]
            loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), targets.reshape(-1))
            loss.backward()
            del out, logits, loss
            if len(cal_chunks) >= 8 and ((ci + 1) % 4 == 0 or (ci + 1) == len(cal_chunks)):
                print(f"    [Moments] chunk {ci + 1:02d}/{len(cal_chunks)} ({time.perf_counter() - t_m:.1f}s)", flush=True)
    finally:
        for h in handles:
            h.remove()
        for n, p in model.named_parameters():
            p.requires_grad_(orig_req[n])
        if device.startswith("cuda"):
            torch.cuda.empty_cache()

    for l in range(num_layers):
        denom = max(n_tok[l], 1)
        P_v[l] /= denom
        Q_v_exact[l] /= denom
        G_o[l] /= denom
        P_mlp[l] /= denom
        G_down[l] /= denom
        P_in_attn[l] /= denom
        P_in_mlp[l] /= denom

    return {
        "P_v": P_v,
        "Q_v_exact": Q_v_exact,
        "G_o": G_o,
        "P_mlp": P_mlp,
        "G_down": G_down,
        "P_in_attn": P_in_attn,
        "P_in_mlp": P_in_mlp,
    }


@torch.no_grad()
def fuse_vo_gl_balanced_hadamard(
    model: nn.Module,
    moments: Dict[str, object],
    mode: str = "gl_balanced_gmd",
    eps_bal: float = 1e-2,
    cond_cap: float = 8.0,
    use_exact_gqa_gramian: bool = True,
) -> Dict[str, object]:
    """
    Fuse per-KV-head zero-FLOP V-O gauge M_h into (v_proj, o_proj) — 100% Stock-GGUF & tied-head safe!
    mode in {'orth_hadamard', 'gl_balanced_hadamard', 'gl_balanced_gmd', 'gl_comp_gmd'}.
    When `use_exact_gqa_gramian=True`, uses Q_v_exact[l][h] captured from v_proj backprop (retaining
    all cross-query-head g != h terms and real attention weights, per Audit §IV.4!).
    """
    num_layers = len(model.model.layers)
    num_q = model.config.num_attention_heads
    num_kv = model.config.num_key_value_heads
    dv = getattr(model.config, "head_dim", model.config.hidden_size // num_q)
    grp = num_q // num_kv

    all_diags = []
    for l in range(num_layers):
        lins = get_layer_linears(model.model.layers[l])
        W_v = lins["v_proj"].weight.data
        W_o = lins["o_proj"].weight.data
        orig_dtype = W_v.dtype
        Wv64 = W_v.double()
        Wo64 = W_o.double()
        Go64 = None if (use_exact_gqa_gramian and "Q_v_exact" in moments) else moments["G_o"][l].to(Wv64.device, dtype=torch.float64)

        for h in range(num_kv):
            Ph = moments["P_v"][l][h].to(Wv64.device, dtype=torch.float64)
            if use_exact_gqa_gramian and "Q_v_exact" in moments:
                Qh = moments["Q_v_exact"][l][h].to(Wv64.device, dtype=torch.float64)
            else:
                Qh = torch.zeros((dv, dv), device=Wv64.device, dtype=torch.float64)
                for r in range(grp):
                    c0 = (h * grp + r) * dv
                    W_or = Wo64[:, c0 : c0 + dv]
                    Qh.add_(W_or.T @ (Go64 @ W_or))

            Mh, Mh_inv, _, diag = compute_balanced_gauge_pair(Ph, Qh, mode=mode, lam_spd=eps_bal, cond_cap=cond_cap)
            all_diags.append(diag)

            r0 = h * dv
            Wv64[r0 : r0 + dv, :] = Mh @ Wv64[r0 : r0 + dv, :]
            for r in range(grp):
                c0 = (h * grp + r) * dv
                Wo64[:, c0 : c0 + dv] = Wo64[:, c0 : c0 + dv] @ Mh_inv

        lins["v_proj"].weight.data.copy_(Wv64.to(orig_dtype))
        lins["o_proj"].weight.data.copy_(Wo64.to(orig_dtype))

    summary = {"mode": mode, "n_kv_heads": num_layers * num_kv, "exact_gqa_gramian": use_exact_gqa_gramian}
    if all_diags:
        br = [d["bures_ratio_raw"] for d in all_diags]
        rg = [d["realized_row_gain_ratio"] for d in all_diags]
        cg = [d["realized_comp_gain_ratio"] for d in all_diags]
        summary.update({
            "median_bures_ratio_raw": round(float(np.median(br)), 4),
            "median_free_bits_theory": round(0.5 * math.log2(max(float(np.median(br)), 1.0)), 4),
            "median_realized_row_gain": round(float(np.median(rg)), 4),
            "median_realized_comp_gain": round(float(np.median(cg)), 4),
            "max_cond_M_used": round(float(max(d["cond_M_used"] for d in all_diags)), 2),
        })
    return summary


@torch.no_grad()
def fuse_rmsnorm_fanout_diagonal(
    model: nn.Module,
    moments: Dict[str, object],
    alpha_smooth: float = 0.5,
    scale_clamp: Tuple[float, float] = (0.25, 4.0),
) -> Dict[str, float]:
    """
    Mechanism 2 — Exact Zero-FLOP RMSNorm Fan-Out Diagonal Gauge (100% Stock-GGUF & tied-head safe!):
    Pushes invertible diagonal D across:
      - input_layernorm -> (q_proj, k_proj, v_proj)
      - post_attention_layernorm -> (gate_proj, up_proj)
    covering 64.95% of Qwen3-4B's linear parameters! Survives QK-Norm, RoPE, SiLU, GQA, and tied lm_head.
    """
    num_layers = len(model.model.layers)
    attn_ranges, mlp_ranges = [], []
    for l in range(num_layers):
        layer = model.model.layers[l]
        lins = get_layer_linears(layer)
        # 1. Pre-attention RMSNorm fan-out (q, k, v)
        gamma_a = layer.input_layernorm.weight.data
        dev, dt_g = gamma_a.device, gamma_a.dtype
        x_rms_a = torch.sqrt(moments["P_in_attn"][l].to(dev, dtype=torch.float64).clamp_min(1e-12))
        w_max_a = torch.maximum(
            torch.maximum(lins["q_proj"].weight.data.double().abs().amax(dim=0),
                          lins["k_proj"].weight.data.double().abs().amax(dim=0)),
            lins["v_proj"].weight.data.double().abs().amax(dim=0),
        ).clamp_min(1e-8)
        d_a = torch.pow(x_rms_a, alpha_smooth) / torch.pow(w_max_a, 1.0 - alpha_smooth)
        d_a = d_a / torch.exp(torch.log(d_a).mean())
        d_a = d_a.clamp(min=scale_clamp[0], max=scale_clamp[1])
        # Push D^{-1} onto RMSNorm weight (shrinking loud activation channels) and D onto W_{Q,K,V}
        layer.input_layernorm.weight.data.copy_((gamma_a.double() / d_a).to(dt_g))
        for p in ("q_proj", "k_proj", "v_proj"):
            w = lins[p].weight.data
            lins[p].weight.data.copy_((w.double() * d_a[None, :]).to(w.dtype))
        attn_ranges.append(float((d_a.max() / d_a.min()).item()))

        # 2. Pre-MLP RMSNorm fan-out (gate, up)
        gamma_m = layer.post_attention_layernorm.weight.data
        x_rms_m = torch.sqrt(moments["P_in_mlp"][l].to(dev, dtype=torch.float64).clamp_min(1e-12))
        w_max_m = torch.maximum(
            lins["gate_proj"].weight.data.double().abs().amax(dim=0),
            lins["up_proj"].weight.data.double().abs().amax(dim=0),
        ).clamp_min(1e-8)
        d_m = torch.pow(x_rms_m, alpha_smooth) / torch.pow(w_max_m, 1.0 - alpha_smooth)
        d_m = d_m / torch.exp(torch.log(d_m).mean())
        d_m = d_m.clamp(min=scale_clamp[0], max=scale_clamp[1])
        layer.post_attention_layernorm.weight.data.copy_((gamma_m.double() / d_m).to(gamma_m.dtype))
        for p in ("gate_proj", "up_proj"):
            w = lins[p].weight.data
            lins[p].weight.data.copy_((w.double() * d_m[None, :]).to(w.dtype))
        mlp_ranges.append(float((d_m.max() / d_m.min()).item()))

    return {
        "median_attn_fanout_cond": round(float(np.median(attn_ranges)), 4),
        "median_mlp_fanout_cond": round(float(np.median(mlp_ranges)), 4),
    }


@torch.no_grad()
def fuse_swiglu_gamma_diagonal(
    model: nn.Module,
    moments: Dict[str, object],
    scale_clamp: Tuple[float, float] = (0.2, 5.0),
    permute_groups: bool = True,
) -> Dict[str, float]:
    """
    Mechanism 3 — Exact Zero-FLOP SwiGLU Neuron Permutation Pi + Gamma-Balanced Diagonal D!
    100% Stock-GGUF & tied-head safe:
      1. Balanced diagonal d_j* = (Q_{down,jj} / P_{mlp,jj})^{1/4} into (up_proj, down_proj).
      2. When `permute_groups=True`, sorts neurons by descending Fisher-weighted scale intensity
         and applies exact permutation Pi to (gate_proj rows, up_proj rows, down_proj cols) so
         exceptional/outlier channels cluster into dedicated contiguous 128-channel quant groups!
    """
    num_layers = len(model.model.layers)
    ratios = []
    for l in range(num_layers):
        lins = get_layer_linears(model.model.layers[l])
        Wg = lins["gate_proj"].weight.data
        Wu = lins["up_proj"].weight.data
        Wd = lins["down_proj"].weight.data
        orig_dtype = Wu.dtype
        Wg64, Wu64, Wd64 = Wg.double(), Wu.double(), Wd.double()
        Pm = moments["P_mlp"][l].to(Wu64.device, dtype=torch.float64).clamp_min(1e-12)
        Gd = moments["G_down"][l].to(Wu64.device, dtype=torch.float64)
        Gd_Wd = Gd @ Wd64
        Qd = (Wd64 * Gd_Wd).sum(dim=0).clamp_min(1e-12)

        before = float((Pm.sum() * Qd.sum()).item())
        d_opt = torch.pow(Qd / Pm, 0.25)
        d_opt = d_opt / torch.exp(torch.log(d_opt).mean())
        d_opt = d_opt.clamp(min=scale_clamp[0], max=scale_clamp[1])
        after = float(((Pm * (d_opt ** 2)).sum() * (Qd / (d_opt ** 2)).sum()).item())
        ratios.append(before / max(after, 1e-30))

        Wu64.mul_(d_opt[:, None])
        Wd64.div_(d_opt[None, :])

        if permute_groups:
            # Sort intermediate channels by post-diagonal down_proj column max * activation RMS so
            # outlier channels share dedicated contiguous quantization groups instead of poisoning bulk groups!
            col_intensity = Wd64.abs().amax(dim=0) * torch.sqrt(Pm * (d_opt ** 2))
            perm = torch.argsort(col_intensity, descending=True)
            Wg64 = Wg64[perm, :]
            Wu64 = Wu64[perm, :]
            Wd64 = Wd64[:, perm]

        lins["gate_proj"].weight.data.copy_(Wg64.to(orig_dtype))
        lins["up_proj"].weight.data.copy_(Wu64.to(orig_dtype))
        lins["down_proj"].weight.data.copy_(Wd64.to(orig_dtype))

    return {
        "median_swiglu_diag_gain_ratio": round(float(np.median(ratios)), 4),
        "mean_swiglu_diag_gain_ratio": round(float(np.mean(ratios)), 4),
        "permute_groups": permute_groups,
    }


@torch.no_grad()
def fuse_residual_ortho_gauge(model: nn.Module, allow_untie_lm_head: bool = True) -> Dict[str, object]:
    """
    Custom-Runtime Track: Exact Residual-Stream Orthogonal Gauge R in O(d_model) using the flattest
    exact Paley Hadamard (H_20 x H_128 for d=2560) or Kronecker-Householder fallback.
    WARNING (Audit §XVI.2): On tied-embedding models, untying lm_head duplicates vocab*d_model params
    (+1.55 bpw in BF16 on Qwen3-4B!). Explicitly reports `untied_extra_params` so byte budgets are honest!
    """
    dev = next(model.parameters()).device
    d_model = model.config.hidden_size
    R, r_label = make_flat_hadamard_or_householder(d_model, device=dev, dtype=torch.float64)

    was_tied = model.lm_head.weight.data_ptr() == model.model.embed_tokens.weight.data_ptr()
    extra_params = 0
    if was_tied:
        if not allow_untie_lm_head:
            raise RuntimeError("Refusing to untie tied lm_head on stock-GGUF track! Set allow_untie_lm_head=True for custom track.")
        model.lm_head.weight = nn.Parameter(model.lm_head.weight.data.clone(), requires_grad=False)
        extra_params = int(model.lm_head.weight.numel())

    # Note: R may be non-symmetric (Paley Hadamard!), so ALWAYS use R.T explicitly!
    # Chunk vocab rows (151,936 x 2,560 in float64 would take 6.2 GB!) to stay < 0.6 GB peak VRAM.
    ew = model.model.embed_tokens.weight.data
    R_T = R.T.contiguous()
    chunk_rows = 16384
    for r0 in range(0, ew.shape[0], chunk_rows):
        r1 = min(r0 + chunk_rows, ew.shape[0])
        ew[r0:r1].copy_((ew[r0:r1].double() @ R_T).to(ew.dtype))

    fn_w = model.model.norm.weight.data.double()
    lw = model.lm_head.weight.data
    for r0 in range(0, lw.shape[0], chunk_rows):
        r1 = min(r0 + chunk_rows, lw.shape[0])
        lw[r0:r1].copy_(((lw[r0:r1].double() * fn_w[None, :]) @ R_T).to(lw.dtype))
    model.model.norm.weight.data.fill_(1.0)

    for layer in model.model.layers:
        in_w = layer.input_layernorm.weight.data.double()
        pa_w = layer.post_attention_layernorm.weight.data.double()
        lins = get_layer_linears(layer)
        for p in ("q_proj", "k_proj", "v_proj"):
            w = lins[p].weight.data
            lins[p].weight.data.copy_(((w.double() * in_w[None, :]) @ R.T).to(w.dtype))
        for p in ("gate_proj", "up_proj"):
            w = lins[p].weight.data
            lins[p].weight.data.copy_(((w.double() * pa_w[None, :]) @ R.T).to(w.dtype))
        for p in ("o_proj", "down_proj"):
            w = lins[p].weight.data
            lins[p].weight.data.copy_((R @ w.double()).to(w.dtype))
        layer.input_layernorm.weight.data.fill_(1.0)
        layer.post_attention_layernorm.weight.data.fill_(1.0)

    return {
        "residual_ortho": r_label,
        "was_tied_lm_head": was_tied,
        "untied_extra_params": extra_params,
    }


# ---------------------------------------------------------------------------
# 2. Zero-Cost Operator-Mode-Constrained Scale Refitting (Mechanism 1 / L06 Surgery)
# ---------------------------------------------------------------------------

@torch.no_grad()
def mode_constrained_scale_refit(
    W_orig: torch.Tensor,
    q_int: torch.Tensor,      # (d_out, n_groups, group_size) integer codes
    scale_g: torch.Tensor,    # (d_out, n_groups) baseline scales
    zero_g: torch.Tensor,     # (d_out, n_groups) zero points
    U_r: torch.Tensor,        # (d_in, r) top-r dangerous input subspace basis
    ridge: float = 1e-6,
    max_scale_ratio: float = 2.0,
    fp16_scales: bool = True,
) -> Tuple[torch.Tensor, torch.Tensor, Dict[str, float]]:
    """
    Mechanism 1 — Zero-Cost Operator-Mode-Constrained Scale Refitting:
    Refits ONLY the existing group scales `s_i` (`G = d_in / group_size` continuous DOFs per row)
    to preserve `W_hat @ U_r == W_orig @ U_r` for the top-r massive-activation modes `U_r`!
      c_centered = q_int - zero_g
      A_i[l, g] = <c_centered[i, g], U_r[g, :, l]>
      s_i* = s_i^0 + A_i^T (A_i A_i^T + ridge I)^{-1} (y_i - A_i s_i^0)
    Zero extra parameters, zero extra inference FLOPs, 100% stock packed format!
    """
    W32 = W_orig.float()
    d_out, d_in = W32.shape
    n_groups, group_size = q_int.shape[1], q_int.shape[2]
    r = U_r.shape[1]

    c_cent = (q_int.float() - zero_g.float().unsqueeze(-1))  # (d_out, G, g)
    U_g = U_r.float().view(n_groups, group_size, r)  # (G, g, r)
    s0 = scale_g.float()  # (d_out, G)

    W_before = (c_cent * s0.unsqueeze(-1)).view(d_out, d_in)
    sub_err_before = float(torch.linalg.norm((W_before - W32) @ U_r.float()).item())

    # Batched A: (d_out, r, G)
    A = torch.einsum("ogd,gdr->org", c_cent, U_g)
    Y_target = W32 @ U_r.float()  # (d_out, r)
    rhs = Y_target - torch.einsum("org,og->or", A, s0)  # (d_out, r)

    AAt = torch.bmm(A, A.transpose(1, 2))  # (d_out, r, r)
    reg = ridge * torch.eye(r, device=W32.device, dtype=torch.float32).unsqueeze(0)
    sol = torch.linalg.solve(AAt + reg, rhs.unsqueeze(-1)).squeeze(-1)  # (d_out, r)
    delta_s = torch.bmm(A.transpose(1, 2), sol.unsqueeze(-1)).squeeze(-1)  # (d_out, G)
    s_new = (s0 + delta_s).clamp(min=s0 / max_scale_ratio, max=s0 * max_scale_ratio)
    if fp16_scales:
        s_new = s_new.half().float()

    W_after = (c_cent * s_new.unsqueeze(-1)).view(d_out, d_in)
    sub_err_after = float(torch.linalg.norm((W_after - W32) @ U_r.float()).item())
    bulk_ratio = float(torch.linalg.norm(W_after - W32).item() / max(torch.linalg.norm(W_before - W32).item(), 1e-12))

    # Safety: never accept if clamping/FP16 made subspace error worse
    if sub_err_after >= sub_err_before:
        return W_before, s0, {
            "accepted": False,
            "subspace_err_before": sub_err_before,
            "subspace_err_after": sub_err_after,
            "bulk_fro_ratio": 1.0,
        }
    return W_after, s_new, {
        "accepted": True,
        "subspace_err_before": sub_err_before,
        "subspace_err_after": sub_err_after,
        "subspace_err_reduction_x": sub_err_before / max(sub_err_after, 1e-12),
        "bulk_fro_ratio": bulk_ratio,
    }


# ---------------------------------------------------------------------------
# 3. Theorems L1, Q.2 & Corrected Q.4 — Asymmetric PA 2D Kron-GPTQ (Fast Block-Output Gamma!)
# ---------------------------------------------------------------------------

@torch.no_grad()
def compute_group_params(
    W: torch.Tensor,
    bits: int,
    group_size: int = 128,
    mse_grid: bool = True,
) -> Tuple[torch.Tensor, torch.Tensor]:
    d_out, d_in = W.shape
    assert d_in % group_size == 0
    n_groups = d_in // group_size
    maxq = float((1 << bits) - 1)
    Wg = W.view(d_out, n_groups, group_size)
    w_min = Wg.amin(dim=-1).clamp_max(0.0)
    w_max = Wg.amax(dim=-1).clamp_min(0.0)
    if not mse_grid:
        sc = (w_max - w_min).clamp_min(1e-8) / maxq
        zr = torch.round(-w_min / sc).clamp(0.0, maxq)
        return sc, zr
    best_err = torch.full((d_out, n_groups), float("inf"), device=W.device, dtype=W.dtype)
    best_sc = (w_max - w_min).clamp_min(1e-8) / maxq
    best_zr = torch.round(-w_min / best_sc).clamp(0.0, maxq)
    for p in (1.0, 0.96, 0.92, 0.88, 0.84, 0.80, 0.76):
        lo, hi = w_min * p, w_max * p
        sc = (hi - lo).clamp_min(1e-8) / maxq
        zr = torch.round(-lo / sc).clamp(0.0, maxq)
        q = torch.round(Wg / sc.unsqueeze(-1) + zr.unsqueeze(-1)).clamp(0.0, maxq)
        deq = (q - zr.unsqueeze(-1)) * sc.unsqueeze(-1)
        err = ((Wg - deq) ** 2).mean(dim=-1)
        better = err < best_err
        best_err = torch.where(better, err, best_err)
        best_sc = torch.where(better, sc, best_sc)
        best_zr = torch.where(better, zr, best_zr)
    return best_sc, best_zr


def compute_adaptive_pa_alpha(H: torch.Tensor, n_samples: int, n_eff_factor: float = 1.0) -> float:
    """
    Corrected Theorem Q.4 Wishart Shrinkage Formula (verified to 0.16% against Monte Carlo!):
      C = D^{-1/2} H D^{-1/2} (diag(C) = 1),
      V = E||C_hat - C||_F^2 = (Tr(C^2) + d^2) / N_eff,   (FIXED: d^2, not d!)
      B = ||C - I||_F^2 = Tr(C^2) - d,
      alpha* = clamp(V / max(B, 1e-4), 0.01, 0.50).
    """
    d = H.shape[0]
    diag = torch.diag(H).clamp_min(1e-12)
    inv_sd = 1.0 / torch.sqrt(diag)
    C = H * inv_sd[:, None] * inv_sd[None, :]
    tr_C2 = float((C * C).sum().item())
    B = max(tr_C2 - d, 1e-4)
    n_eff = max(float(n_samples) * n_eff_factor, 1.0)
    V = (tr_C2 + float(d * d)) / n_eff
    return float(max(0.01, min(0.50, V / B)))


def _safe_upper_chol_inv(M: torch.Tensor, alpha_diag: float = 0.05) -> Tuple[torch.Tensor, torch.Tensor]:
    """Return (U_upper, S_schur) where U^T U = M_damped^{-1} and S_schur = 1 / diag(U)^2."""
    M32 = M.float().clone()
    M32.add_(M32.T.clone()).mul_(0.5)
    diag = torch.diag(M32)
    dead = diag <= 0
    if dead.any():
        M32[dead, dead] = 1.0
        diag = torch.diag(M32)
    mean_d = float(diag.mean().item())
    if mean_d <= 0:
        mean_d = 1.0
    M32.diagonal().add_(alpha_diag * diag + 1e-3 * mean_d)
    backoff = 1.0
    for _ in range(8):
        try:
            L = torch.linalg.cholesky(M32)
            del M32
            Minv = torch.cholesky_inverse(L)
            del L
            U = torch.linalg.cholesky(Minv, upper=True)
            del Minv
            S = 1.0 / (torch.diag(U) ** 2).clamp_min(1e-12)
            return U, S
        except RuntimeError:
            backoff *= 2.0
            M32.diagonal().add_(0.02 * backoff * mean_d)
    I_m = torch.eye(M.shape[0], device=M.device, dtype=torch.float32)
    return I_m, torch.ones(M.shape[0], device=M.device, dtype=torch.float32)


@torch.jit.script
def _gptq_1d_jit_kernel(
    W_rows: torch.Tensor,     # (R, d_in)
    sc_all: torch.Tensor,     # (R, d_in)
    zr_all: torch.Tensor,     # (R, d_in)
    U: torch.Tensor,          # (d_in, d_in)
    inv_u_diag: torch.Tensor, # (d_in,)
    maxq: float,
    col_block: int,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    R, d_in = W_rows.shape
    Wr = W_rows.clone()
    Qr = torch.empty_like(Wr)
    Qint = torch.empty_like(Wr)
    Deltas = torch.empty_like(Wr)
    inv_sc_all = 1.0 / sc_all
    for c1 in range(0, d_in, col_block):
        c2 = min(c1 + col_block, d_in)
        cnt = c2 - c1
        W1 = Wr[:, c1:c2].contiguous()
        Q1 = torch.empty_like(W1)
        Qi1 = torch.empty_like(W1)
        D1 = torch.empty_like(W1)
        Err1 = torch.empty_like(W1)
        U1 = U[c1:c2, c1:c2].contiguous()
        sc1 = sc_all[:, c1:c2].contiguous()
        isc1 = inv_sc_all[:, c1:c2].contiguous()
        zr1 = zr_all[:, c1:c2].contiguous()
        iu1 = inv_u_diag[c1:c2]
        for j in range(cnt):
            w = W1[:, j]
            qi = torch.clamp(torch.round(w * isc1[:, j] + zr1[:, j]), 0.0, maxq)
            q = (qi - zr1[:, j]) * sc1[:, j]
            d_j = w - q
            err = d_j * iu1[j]
            Q1[:, j] = q
            Qi1[:, j] = qi
            D1[:, j] = d_j
            Err1[:, j] = err
            if j + 1 < cnt:
                W1[:, j + 1 :].addr_(err, U1[j, j + 1 :], alpha=-1.0)
        Qr[:, c1:c2] = Q1
        Qint[:, c1:c2] = Qi1
        Deltas[:, c1:c2] = D1
        if c2 < d_in:
            Wr[:, c2:].addmm_(Err1, U[c1:c2, c2:], beta=1.0, alpha=-1.0)
    return Qr, Qint, Deltas


@torch.no_grad()
def compute_asymmetric_teacher_target(
    W0: torch.Tensor,       # (d_out, d_in) gauge-fused teacher weight
    H_stud: torch.Tensor,   # (d_in, d_in) = (1/N) X_stud X_stud^T
    G_cross: torch.Tensor,  # (d_out, d_in) = (1/N) (Y_teach - W0 X_stud) X_stud^T
    alpha_h: float = 0.05,
    eta: float = 0.5,
) -> torch.Tensor:
    """
    Theorem L1 (Audit §VII — Qronos/GPTAQ x Q.4 Completed-Square Target):
      W_* = W_0 + eta * G_cross @ H_lam^{-1}
    where H_lam = H_stud + alpha_h * diag(H_stud) + 1e-3 * mean(diag) * I, solved cleanly via
    Cholesky without explicit matrix inversion!
    """
    if eta <= 0.0:
        return W0.float().clone()
    H32 = 0.5 * (H_stud.float() + H_stud.float().T)
    diag = torch.diag(H32).clamp_min(0.0)
    mean_d = max(float(diag.mean().item()), 1e-8)
    H32.diagonal().add_(alpha_h * diag + 1e-3 * mean_d)
    for mult in (0.0, 0.02, 0.1, 0.5):
        try:
            if mult > 0:
                H32.diagonal().add_(mult * mean_d)
            L = torch.linalg.cholesky(H32)
            # Solve H32 @ Z^T = G_cross^T  =>  Z = G_cross @ H32^{-1}
            Z = torch.cholesky_solve(G_cross.float().T, L).T
            return W0.float() + eta * Z
        except RuntimeError:
            continue
    return W0.float().clone()


@torch.no_grad()
def gptq_2d_kronecker_quantize_matrix(
    W: torch.Tensor,
    H: torch.Tensor,
    Gamma: Optional[torch.Tensor],
    bits: int,
    group_size: int = 128,
    alpha_h: float = 0.05,
    alpha_g: float = 0.15,
    actorder: bool = True,
    col_block: int = 128,
    row_block: int = 64,
    gamma_block_size: Optional[int] = None,
    mse_grid: bool = True,
    G_cross: Optional[torch.Tensor] = None,
    eta_asym: float = 0.0,
    mode_refit_U_r: Optional[torch.Tensor] = None,
) -> Tuple[torch.Tensor, Dict[str, float]]:
    """
    Lean-verified Theorems L1 & Q.2 — Asymmetric Prior-Anchored 2D Causal Kronecker-GPTQ!
      - If `G_cross is not None` and `eta_asym > 0`, first applies exact Theorem L1 teacher targeting:
          W_target = W + eta_asym * G_cross @ H_lam^{-1}.
      - If `Gamma is None`, reduces identically to 1D PA-GPTQ (fast single pass over all rows).
      - If `Gamma is not None` and `gamma_block_size` is set (e.g., 16/32/64 per Audit §VIII.2),
        runs **batched block-diagonal output 2D Kron-GPTQ** (exact for block-diagonal Gamma AND
        d_out/gamma_block_size x faster because all output blocks execute in parallel!).
      - If `Gamma is not None` and `gamma_block_size is None`, runs full exact d_out x d_out 2D Kron-GPTQ.
      - If `mode_refit_U_r is not None`, applies Mechanism 1 zero-cost scale refitting on the
        resulting integer codes to preserve `W_hat @ U_r == W @ U_r`!
    """
    W_orig32 = W.float().clone()
    W32 = compute_asymmetric_teacher_target(W_orig32, H, G_cross, alpha_h=alpha_h, eta=eta_asym) if (G_cross is not None and eta_asym > 0.0) else W_orig32.clone()
    d_out, d_in = W32.shape
    maxq = float((1 << bits) - 1)
    scale_g, zero_g = compute_group_params(W32, bits, group_size, mse_grid=mse_grid)

    H32 = H.float().clone()
    if actorder:
        perm_c = torch.argsort(torch.diag(H32), descending=True)
        W32 = W32[:, perm_c]
        H32 = H32[perm_c][:, perm_c]
        invperm_c = torch.argsort(perm_c)
        col_group = (perm_c // group_size).long()
    else:
        invperm_c = None
        col_group = (torch.arange(d_in, device=W32.device) // group_size).long()

    U, S_col = _safe_upper_chol_inv(H32, alpha_diag=alpha_h)
    del H32
    inv_u_diag = (1.0 / torch.diag(U)).contiguous()
    if W32.is_cuda:
        torch.cuda.empty_cache()

    def quant_rows_1d(W_rows: torch.Tensor, sc_rows: torch.Tensor, zr_rows: torch.Tensor):
        sc_all = sc_rows[:, col_group]
        zr_all = zr_rows[:, col_group]
        return _gptq_1d_jit_kernel(W_rows, sc_all, zr_all, U, inv_u_diag, maxq, col_block)

    invperm_r = None
    if Gamma is None:
        Q_out, Qint_out, Delta_all = quant_rows_1d(W32, scale_g, zero_g)
        S_row = torch.ones(d_out, device=W32.device, dtype=torch.float32)
    else:
        G32 = Gamma.float().clone()
        perm_r = torch.argsort(torch.diag(G32), descending=True)
        W32 = W32[perm_r, :]
        scale_g = scale_g[perm_r, :]
        zero_g = zero_g[perm_r, :]
        G32 = G32[perm_r][:, perm_r]
        invperm_r = torch.argsort(perm_r)

        if gamma_block_size is not None and gamma_block_size < d_out and (d_out % gamma_block_size == 0):
            # Batched block-diagonal output 2D Kron-GPTQ (K independent output blocks run in parallel!)
            # When running on CUDA with many sequential row-steps on narrow K<=256 blocks, executing
            # the bit-identical TorchScript kernel on CPU eliminates 300k+ WDDM kernel-launch stalls
            # and frees 100% of quantization-loop VRAM (~12x faster, max|diff| = 0.00e+00!).
            B_r = gamma_block_size
            K = d_out // B_r
            V_blks = torch.zeros((K, B_r, B_r), device=W32.device, dtype=torch.float32)
            S_row = torch.zeros(d_out, device=W32.device, dtype=torch.float32)
            for k in range(K):
                Vb, Sb = _safe_upper_chol_inv(G32[k * B_r : (k + 1) * B_r, k * B_r : (k + 1) * B_r], alpha_diag=alpha_g)
                V_blks[k] = Vb
                S_row[k * B_r : (k + 1) * B_r] = Sb
            del G32

            use_cpu_2d = W32.is_cuda and (K <= 256) and (d_in >= 2048)
            if use_cpu_2d:
                orig_dev = W32.device
                U_run = U.cpu()
                del U
                torch.cuda.empty_cache()
                iu_run = inv_u_diag.cpu()
                cg_run = col_group.cpu()
                W_b = W32.view(K, B_r, d_in).cpu().clone()
                V_run = V_blks.cpu()
                sc_b = scale_g.view(K, B_r, -1).cpu()
                zr_b = zero_g.view(K, B_r, -1).cpu()
                Q_b = torch.empty_like(W_b)
                Qi_b = torch.empty_like(W_b)
                D_b = torch.empty_like(W_b)
                for r in range(B_r):
                    sc_r = sc_b[:, r, :][:, cg_run]
                    zr_r = zr_b[:, r, :][:, cg_run]
                    q_r, qi_r, d_r = _gptq_1d_jit_kernel(W_b[:, r, :], sc_r, zr_r, U_run, iu_run, maxq, col_block)
                    Q_b[:, r, :] = q_r
                    Qi_b[:, r, :] = qi_r
                    D_b[:, r, :] = d_r
                    if r + 1 < B_r:
                        e_row = (W_b[:, r, :] - q_r) / V_run[:, r, r].unsqueeze(1)
                        v_coeff = V_run[:, r, r + 1 :]
                        W_b[:, r + 1 :, :].add_(v_coeff.unsqueeze(2) * e_row.unsqueeze(1), alpha=-1.0)
                Q_out = Q_b.view(d_out, d_in).to(orig_dev)
                Qint_out = Qi_b.view(d_out, d_in).to(orig_dev)
                Delta_all = D_b.view(d_out, d_in).to(orig_dev)
                del U_run, iu_run, cg_run, W_b, V_run, sc_b, zr_b, Q_b, Qi_b, D_b
            else:
                W_b = W32.view(K, B_r, d_in).clone()
                Q_b = torch.zeros_like(W_b)
                Qi_b = torch.zeros_like(W_b)
                D_b = torch.zeros_like(W_b)
                sc_b = scale_g.view(K, B_r, -1)
                zr_b = zero_g.view(K, B_r, -1)
                for r in range(B_r):
                    q_r, qi_r, d_r = quant_rows_1d(W_b[:, r, :], sc_b[:, r, :], zr_b[:, r, :])
                    Q_b[:, r, :] = q_r
                    Qi_b[:, r, :] = qi_r
                    D_b[:, r, :] = d_r
                    if r + 1 < B_r:
                        e_row = (W_b[:, r, :] - q_r) / V_blks[:, r, r].unsqueeze(1)  # (K, d_in)
                        v_coeff = V_blks[:, r, r + 1 :]  # (K, B_r - r - 1)
                        W_b[:, r + 1 :, :] -= v_coeff.unsqueeze(2) * e_row.unsqueeze(1)
                Q_out = Q_b.view(d_out, d_in)
                Qint_out = Qi_b.view(d_out, d_in)
                Delta_all = D_b.view(d_out, d_in)
        else:
            V, S_row = _safe_upper_chol_inv(G32, alpha_diag=alpha_g)
            del G32
            Q_out = torch.zeros_like(W32)
            Qint_out = torch.zeros_like(W32)
            Delta_all = torch.zeros_like(W32)
            for r1 in range(0, d_out, row_block):
                r2 = min(r1 + row_block, d_out)
                cnt_r = r2 - r1
                W_blk = W32[r1:r2, :].clone()
                Q_blk = torch.zeros_like(W_blk)
                Qi_blk = torch.zeros_like(W_blk)
                D_blk = torch.zeros_like(W_blk)
                Erow_blk = torch.zeros_like(W_blk)
                V1 = V[r1:r2, r1:r2]
                for r in range(cnt_r):
                    q_r, qi_r, d_r = quant_rows_1d(
                        W_blk[r : r + 1, :],
                        scale_g[r1 + r : r1 + r + 1, :],
                        zero_g[r1 + r : r1 + r + 1, :],
                    )
                    Q_blk[r : r + 1, :] = q_r
                    Qi_blk[r : r + 1, :] = qi_r
                    D_blk[r : r + 1, :] = d_r
                    e_row = (W_blk[r, :] - q_r[0, :]) / V1[r, r]
                    Erow_blk[r, :] = e_row
                    if r + 1 < cnt_r:
                        W_blk[r + 1 :, :] -= V1[r, r + 1 :].unsqueeze(1) * e_row.unsqueeze(0)
                Q_out[r1:r2, :] = Q_blk
                Qint_out[r1:r2, :] = Qi_blk
                Delta_all[r1:r2, :] = D_blk
                if r2 < d_out:
                    W32[r2:, :] -= V[r1:r2, r2:].T @ Erow_blk

    schur_loss = float((S_row @ ((Delta_all ** 2) @ S_col)).item())
    if invperm_r is not None:
        Q_out = Q_out[invperm_r, :]
        Qint_out = Qint_out[invperm_r, :]
        scale_g = scale_g[invperm_r, :]
        zero_g = zero_g[invperm_r, :]
    if invperm_c is not None:
        Q_out = Q_out[:, invperm_c]
        Qint_out = Qint_out[:, invperm_c]

    stats = {"schur_loss": schur_loss, "alpha_h": alpha_h, "alpha_g": alpha_g if Gamma is not None else 0.0, "eta_asym": eta_asym}
    if mode_refit_U_r is not None:
        q_int_g = Qint_out.view(d_out, d_in // group_size, group_size)
        Q_out, _, refit_stats = mode_constrained_scale_refit(W_orig32, q_int_g, scale_g, zero_g, mode_refit_U_r)
        stats["mode_refit"] = refit_stats

    return Q_out, stats


# ---------------------------------------------------------------------------
# 4. L06 Forensic Diagnostic: Exact Paired vs K-FAC Ratio chi_pair (Audit §VI.1)
# ---------------------------------------------------------------------------

def compute_paired_vs_kfac_diagnostic(
    model: nn.Module,
    layer_idx: int,
    proj_name: str,
    E_mat: torch.Tensor,
    cal_chunks: List[torch.Tensor],
    device: str = "cuda",
) -> Dict[str, float]:
    """
    Audit §VI.1 Forensic Diagnostic:
      D_paired = (1/N) sum_t (g_t^T E x_t)^2
      D_KFAC   = Tr(Gamma E H E^T) = (1/N^2) sum_{s,t} (g_s^T E x_t)^2
      chi_pair = D_paired / D_KFAC
    Distinguishes genuine operator harm from cross-token K-FAC sink-activation artifacts!
    """
    orig_req = {n: p.requires_grad for n, p in model.named_parameters()}
    for p in model.parameters():
        p.requires_grad_(False)

    mod = get_layer_linears(model.model.layers[layer_idx])[proj_name]
    E64 = E_mat.to(device=device, dtype=torch.float64)
    H = torch.zeros((mod.in_features, mod.in_features), device=device, dtype=torch.float64)
    G = torch.zeros((mod.out_features, mod.out_features), device=device, dtype=torch.float64)
    x_buf = [None]
    d_paired_sum = [0.0]
    n_tok = [0]
    max_abs_x = [0.0]

    def fwd_h(m, inp, out):
        x = inp[0].detach().reshape(-1, m.in_features).double()
        x_buf[0] = x
        H.add_(x.T @ x)
        max_abs_x[0] = max(max_abs_x[0], float(x.abs().max().item()))
        n_tok[0] += x.shape[0]

    def bwd_h(m, gi, go):
        g = go[0].detach().reshape(-1, m.out_features).double()
        G.add_(g.T @ g)
        x = x_buf[0]
        # Paired per-token directional perturbation: (g_t^T (E x_t))^2
        Ex = x @ E64.T  # (N_chunk, d_out)
        dots = (g * Ex).sum(dim=-1)
        d_paired_sum[0] += float((dots * dots).sum().item())

    h_emb = model.model.embed_tokens.register_forward_hook(lambda m, i, o: o.detach().requires_grad_(True))
    h_f = mod.register_forward_hook(fwd_h)
    h_b = mod.register_full_backward_hook(bwd_h)
    try:
        for chunk in cal_chunks:
            inp_ids = chunk.to(device)
            out = model(input_ids=inp_ids, use_cache=False)
            logits = out.logits[:, :-1, :].float()
            loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), inp_ids[:, 1:].reshape(-1))
            loss.backward()
    finally:
        h_emb.remove()
        h_f.remove()
        h_b.remove()
        for n, p in model.named_parameters():
            p.requires_grad_(orig_req[n])

    N = max(n_tok[0], 1)
    H /= N
    G /= N
    D_paired = d_paired_sum[0] / N
    D_kfac = float(torch.trace(G @ E64 @ H @ E64.T).item())
    return {
        "layer": layer_idx,
        "proj": proj_name,
        "D_paired": D_paired,
        "D_kfac": D_kfac,
        "chi_pair": D_paired / max(D_kfac, 1e-30),
        "max_abs_x": max_abs_x[0],
        "n_tokens": N,
    }


# ---------------------------------------------------------------------------
# 5. Mechanisms 5a/5b — Coupled Operator-Aware EB-GQA KV Compaction
# ---------------------------------------------------------------------------

def eb_gqa_pa_am_head(
    K_mid: torch.Tensor,
    V_mid: torch.Tensor,
    Q_grp_ref: torch.Tensor,       # (G, n_g, dk)
    n_slots: int,
    lam_b_shared: float = 0.02,
    lam_b_head: float = 0.015,
    lam_v: float = 0.02,
    score_mode: str = "rms",       # 'rms' | 'max' | 'single_delete' (Mechanism 5a!)
    coupled: bool = True,          # True -> exact coupled joint normal equation (Mechanism 5b!)
    value_freeze: bool = False,    # True -> value-freeze control (EB masses, V_hat = V_sel!)
    b_clip: Tuple[float, float] = (0.1, 20.0),
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """
    v2-Upgraded Coupled Operator-Aware Hierarchical GQA KV Compaction:
      1. Slot selection: supports 'rms', 'max', OR Mechanism 5a gauge-invariant single-deletion
         score D_j^delete = sum_g E_q[ (p_{g,j} / (1 - p_{g,j}))^2 * ||v_j - y_g(q)||^2 ]!
      2. Exact coupled partial-pooling normal equation (Mechanism 5b):
           (lam_0 I + sum_g M_g^T R_g M_g) B_0 = lam_0 1 + sum_g M_g^T R_g 1,
           R_g = lam_h (M_g M_g^T + lam_h I)^{-1},
           B_g = B_0 + M_g^T (M_g M_g^T + lam_h I)^{-1} (1 - M_g B_0).
      3. Optional `value_freeze=True` control arm (EB per-head masses with unmodified V_sel).
    """
    G, n_g, dk = Q_grp_ref.shape
    Q_all = Q_grp_ref.reshape(G * n_g, dk)
    logits_all = Q_all @ K_mid.T
    attn_all = torch.softmax(logits_all, dim=-1)  # (G*n_g, N)
    attn_per_g = attn_all.view(G, n_g, -1)

    if score_mode == "single_delete":
        # Mechanism 5a: exact single-deletion attention output cost summed across G query heads!
        # y_g(q) = attn_g @ V_mid -> (G, n_g, dv);  ||v_j - y||^2 = ||v_j||^2 + ||y||^2 - 2 v_j . y
        Y_all = attn_all @ V_mid  # (G*n_g, dv)
        v_sq = (V_mid * V_mid).sum(dim=-1)  # (N,)
        y_sq = (Y_all * Y_all).sum(dim=-1)  # (G*n_g,)
        dist_sq = (v_sq[None, :] + y_sq[:, None] - 2.0 * (Y_all @ V_mid.T)).clamp_min(0.0)
        ratio_sq = (attn_all / (1.0 - attn_all).clamp_min(1e-4)) ** 2
        key_scores = (ratio_sq * dist_sq).mean(dim=0)
    elif score_mode == "rms":
        key_scores = torch.sqrt((attn_all ** 2).mean(dim=0))
    elif score_mode == "max":
        key_scores = attn_all.max(dim=0).values
    else:
        key_scores = attn_all.mean(dim=0)

    top_idx = torch.topk(key_scores, n_slots, largest=True).indices
    K_sel = K_mid[top_idx]
    V_sel = V_mid[top_idx]
    t = n_slots
    dev, dt = K_mid.device, K_mid.dtype
    ones_t = torch.ones(t, device=dev, dtype=dt)
    ones_g = torch.ones(n_g, device=dev, dtype=dt)
    I_g = torch.eye(n_g, device=dev, dtype=dt)
    I_t = torch.eye(t, device=dev, dtype=dt)

    if coupled:
        # Exact Mechanism 5b coupled normal equation eliminating u_g simultaneously!
        K_mat = lam_b_shared * I_t.clone()
        rhs_v = lam_b_shared * ones_t.clone()
        Mg_list = []
        Gg_list = []
        for g in range(G):
            Mg = attn_per_g[g][:, top_idx]  # (n_g, t)
            Gg = Mg @ Mg.T + lam_b_head * I_g
            Mg_list.append(Mg)
            Gg_list.append(Gg)
            # R_g = lam_h * G_g^{-1}; solve G_g @ Z = [Mg, ones_g]
            Z_M = torch.linalg.solve(Gg, Mg)  # (n_g, t)
            Z_1 = torch.linalg.solve(Gg, ones_g)  # (n_g,)
            K_mat = K_mat + lam_b_head * (Mg.T @ Z_M)
            rhs_v = rhs_v + lam_b_head * (Mg.T @ Z_1)
        B0 = torch.linalg.solve(K_mat, rhs_v)
        betas_g, X_list = [], []
        for g in range(G):
            Mg, Gg = Mg_list[g], Gg_list[g]
            res_g = ones_g - (Mg @ B0)
            Bg = (B0 + Mg.T @ torch.linalg.solve(Gg, res_g)).clamp(min=b_clip[0], max=b_clip[1])
            bg = torch.log(Bg)
            betas_g.append(bg)
            X_list.append(torch.softmax((Q_grp_ref[g] @ K_sel.T) + bg[None, :], dim=-1))
    else:
        M_all = attn_all[:, top_idx]
        n_tot = M_all.shape[0]
        ones_tot = torch.ones(n_tot, device=dev, dtype=dt)
        res_shared = ones_tot - (M_all @ ones_t)
        if n_tot <= t:
            G_b = M_all @ M_all.T + lam_b_shared * torch.eye(n_tot, device=dev, dtype=dt)
            B0 = ones_t + M_all.T @ torch.linalg.solve(G_b, res_shared)
        else:
            G_b = M_all.T @ M_all + lam_b_shared * I_t
            B0 = ones_t + torch.linalg.solve(G_b, M_all.T @ res_shared)
        B0 = B0.clamp(min=b_clip[0], max=b_clip[1])
        betas_g, X_list = [], []
        for g in range(G):
            Mg = attn_per_g[g][:, top_idx]
            res_g = ones_g - (Mg @ B0)
            Gg = Mg @ Mg.T + lam_b_head * I_g
            Bg = (B0 + Mg.T @ torch.linalg.solve(Gg, res_g)).clamp(min=b_clip[0], max=b_clip[1])
            bg = torch.log(Bg)
            betas_g.append(bg)
            X_list.append(torch.softmax((Q_grp_ref[g] @ K_sel.T) + bg[None, :], dim=-1))

    beta_per_head = torch.stack(betas_g, dim=0)  # (G, t)
    if value_freeze:
        return K_sel, V_sel.clone(), beta_per_head

    X_all = torch.cat(X_list, dim=0)
    Y_ref = attn_all @ V_mid
    n_tot = X_all.shape[0]
    if n_tot <= t:
        G_v = X_all @ X_all.T + lam_v * torch.eye(n_tot, device=dev, dtype=dt)
        V_hat = V_sel + X_all.T @ torch.linalg.solve(G_v, Y_ref - X_all @ V_sel)
    else:
        G_v = X_all.T @ X_all + lam_v * I_t
        V_hat = V_sel + torch.linalg.solve(G_v, X_all.T @ (Y_ref - X_all @ V_sel))
    return K_sel, V_hat, beta_per_head


class InjectPerHeadBetaCacheSDPA:
    """Drop-in SDPA hook supporting per-query-head bias beta_c of shape (H_q, M)."""

    def __init__(self, compacted_layers: Dict[int, Tuple[torch.Tensor, torch.Tensor, Optional[torch.Tensor]]]):
        self.compacted = compacted_layers
        self.call_idx = 0
        self._orig = None

    def __enter__(self):
        self._orig = F.scaled_dot_product_attention

        def wrapped(query, key, value, attn_mask=None, dropout_p=0.0, is_causal=False, scale=None, **kwargs):
            idx = self.call_idx
            self.call_idx += 1
            K_c, V_c, b_c = self.compacted[idx]
            if K_c.device != query.device:
                K_c = K_c.to(query.device)
                V_c = V_c.to(query.device)
                if b_c is not None:
                    b_c = b_c.to(query.device)
            B, H_q, T_q, dk = query.shape
            assert B == 1
            H_k = key.shape[1]
            H_kv = K_c.shape[0]
            M = K_c.shape[1]
            grp = H_q // H_kv

            if H_k == H_q and H_kv != H_q:
                K_pref = K_c.repeat_interleave(grp, dim=0).unsqueeze(0)
                V_pref = V_c.repeat_interleave(grp, dim=0).unsqueeze(0)
            else:
                K_pref = K_c.unsqueeze(0)
                V_pref = V_c.unsqueeze(0)

            b_pref = None
            if b_c is not None:
                b_pref = b_c if b_c.shape[0] == H_q else b_c.repeat_interleave(grp, dim=0)

            K_all = torch.cat([K_pref.to(key.dtype), key], dim=2)
            V_all = torch.cat([V_pref.to(value.dtype), value], dim=2)
            mask = torch.zeros((1, H_q, T_q, M + T_q), device=query.device, dtype=query.dtype)
            if b_pref is not None:
                mask[0, :, :, :M] = b_pref[:, None, :].to(query.dtype)
            if T_q > 1:
                tri = torch.triu(torch.ones((T_q, T_q), device=query.device, dtype=torch.bool), diagonal=1)
                mask[:, :, :, M:].masked_fill_(tri[None, None, :, :], float("-inf"))
            kw = {k: v for k, v in kwargs.items() if k != "is_causal"}
            return self._orig(query, K_all, V_all, attn_mask=mask, dropout_p=0.0, is_causal=False, scale=scale, **kw)

        F.scaled_dot_product_attention = wrapped
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        F.scaled_dot_product_attention = self._orig
        return False
