# e2e_kv_engine.py
# Unified All-Layer Live Biased-KV Cache Compaction Engine for GPT-2, Pythia-160M, and Qwen3-4B (GQA)
# Supports:
#   - full_kv            : Exact uncompressed KV parity reference
#   - streaming_recency  : Sink + most-recent middle tokens (StreamingLLM / sliding window)
#   - attn_topk_max      : SnapKV / H2O top-M middle tokens by max prefix attention
#   - attn_topk_rms      : Top-M middle tokens by RMS prefix attention
#   - mit_am_default     : MIT arXiv:2602.16284 default (max, nnls_iters=0, [1e-12, inf], lstsq around 0)
#   - mit_am_rms_pg2     : MIT arXiv:2602.16284 official Qwen3-4B QA recipe (rms, nnls_iters=2, [0.05, 20], lstsq around 0)
#   - mit_am_rms_ridge0  : MIT zero-centered ridge ablation (rms, nnls_iters=2, [0.05, 20], ridge lam=0.02 around 0)
#   - pa_am_max          : Theorem MMA.10b Prior-Anchored Dual-Ridge AM (max, B0=1 & V0=V_sel, lam_b=0.02, lam_v=0.02)
#   - pa_am_rms          : Theorem MMA.10b Prior-Anchored Dual-Ridge AM (rms, B0=1 & V0=V_sel, lam_b=0.02, lam_v=0.02)
#   - max_nbac85_cent    : Ablation: 85% max needles + 15% mass-corrected centroid tail
#   - max_nbac85_curv    : Ablation: 85% max needles + 15% Theorem MMA.2c curvature-gauge tail
#   - max_nbac85_curv_pa : Theorem MMA.11 + MMA.2c + MMA.10b (85% max needles + 15% curvature tail + V0-anchored ridge)
#   - rg_pa_nbac85       : Theorem MMA.8 + MMA.2c + MMA.10b (zero-cost R_g > 8 -> pa_am_max, else max_nbac85_curv_pa)
#   - rg_pa_nbac85_rms   : Theorem MMA.8 + MMA.2c + MMA.10b (zero-cost R_g > 8 -> pa_am_rms, else rms_nbac85_curv_pa)
import math
import time
from typing import Dict, List, Optional, Tuple

import numpy as np
import torch
import torch.nn.functional as F

EPS = 1e-12


class CaptureAllLayersSDPA:
    """
    Intercept exact post-RoPE (Q, K, V) across ALL layers during prefix prefill.
    When `max_q_capture` is set, subsamples Q inside the hook (keeping the full `recent_len` tail
    PLUS evenly-spaced context_prefill queries) so even an untruncated 8,000-token QuALITY article
    stores < 45 MB of Q across all 36 layers of Qwen3-4B instead of 2.1 GB!
    """

    def __init__(
        self,
        num_layers: int,
        num_kv_heads: int,
        offload_cpu: bool = False,
        max_q_capture: Optional[int] = None,
        recent_len: int = 128,
    ):
        self.num_layers = num_layers
        self.num_kv_heads = num_kv_heads
        self.offload_cpu = offload_cpu
        self.max_q_capture = max_q_capture
        self.recent_len = recent_len
        self.captured: Dict[int, Dict[str, torch.Tensor]] = {}
        self.call_idx = 0
        self._orig = None

    def __enter__(self):
        self._orig = F.scaled_dot_product_attention

        def wrapped(query, key, value, attn_mask=None, dropout_p=0.0, is_causal=False, scale=None, **kwargs):
            idx = self.call_idx
            self.call_idx += 1
            out = self._orig(
                query, key, value,
                attn_mask=attn_mask,
                dropout_p=dropout_p,
                is_causal=is_causal,
                scale=scale,
                **kwargs,
            )
            if idx < self.num_layers:
                H_k = key.shape[1]
                T = query.shape[2]
                dk = query.shape[-1]
                sc = (1.0 / math.sqrt(dk)) if scale is None else float(scale)
                q_full = query[0].detach()  # (H_q, T, dk)
                k0 = key[0].detach()
                v0 = value[0].detach()
                if H_k != self.num_kv_heads:
                    grp = H_k // self.num_kv_heads
                    k0 = k0[::grp]
                    v0 = v0[::grp]

                if self.max_q_capture is not None and T > self.max_q_capture:
                    # Store BOTH exact recent tail AND evenly-spaced context_prefill queries!
                    rec = min(self.recent_len, T)
                    q_rec = q_full[:, T - rec :, :].contiguous()
                    idx_ctx = torch.linspace(0, T - 1, self.max_q_capture, device=q_full.device).long()
                    q_ctx = q_full[:, idx_ctx, :].contiguous()
                    entry = {
                        "Q_recent": q_rec.cpu() if self.offload_cpu else q_rec,
                        "Q_ctx": q_ctx.cpu() if self.offload_cpu else q_ctx,
                        "H_q": q_full.shape[0],
                        "T": T,
                        "K": k0.cpu() if self.offload_cpu else k0,
                        "V": v0.cpu() if self.offload_cpu else v0,
                        "scale": sc,
                    }
                else:
                    entry = {
                        "Q": q_full.cpu() if self.offload_cpu else q_full,
                        "H_q": q_full.shape[0],
                        "T": T,
                        "K": k0.cpu() if self.offload_cpu else k0,
                        "V": v0.cpu() if self.offload_cpu else v0,
                        "scale": sc,
                    }
                self.captured[idx] = entry
            return out

        F.scaled_dot_product_attention = wrapped
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        F.scaled_dot_product_attention = self._orig
        return False


class InjectCompactedCacheSDPA:
    """
    Inject per-layer compacted prefix (K_comp, V_comp, beta_comp) into ALL layers during a
    continuation/question forward pass (with exact original position_ids!), combining the
    compacted prefix with causal self-attention over the suffix tokens in ONE exact SDPA call.
    """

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

            if H_k == H_q and H_kv != H_q:
                grp = H_q // H_kv
                K_pref = K_c.repeat_interleave(grp, dim=0).unsqueeze(0)
                V_pref = V_c.repeat_interleave(grp, dim=0).unsqueeze(0)
                b_pref = b_c.repeat_interleave(grp, dim=0) if b_c is not None else None
            elif H_k == H_kv:
                K_pref = K_c.unsqueeze(0)
                V_pref = V_c.unsqueeze(0)
                b_pref = b_c.repeat_interleave(H_q // H_kv, dim=0) if b_c is not None else None
            else:
                raise RuntimeError(f"Unexpected head shapes: H_q={H_q}, H_k={H_k}, H_kv={H_kv}")

            K_all = torch.cat([K_pref.to(key.dtype), key], dim=2)
            V_all = torch.cat([V_pref.to(value.dtype), value], dim=2)

            mask = torch.zeros((1, H_q, T_q, M + T_q), device=query.device, dtype=query.dtype)
            if b_pref is not None:
                mask[0, :, :, :M] = b_pref[:, None, :].to(query.dtype)
            if T_q > 1:
                tri = torch.triu(torch.ones((T_q, T_q), device=query.device, dtype=torch.bool), diagonal=1)
                mask[:, :, :, M:].masked_fill_(tri[None, None, :, :], float("-inf"))

            kw = {k: v for k, v in kwargs.items() if k != "is_causal"}
            return self._orig(
                query, K_all, V_all,
                attn_mask=mask,
                dropout_p=0.0,
                is_causal=False,
                scale=scale,
                **kw,
            )

        F.scaled_dot_product_attention = wrapped
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        F.scaled_dot_product_attention = self._orig
        return False


def _centroid_mass_even(K_mid: torch.Tensor, V_mid: torch.Tensor, q0: torch.Tensor, n_slots: int):
    """Mass-corrected centroid for arbitrary N and n_slots."""
    N, dk = K_mid.shape
    dv = V_mid.shape[1]
    if N % n_slots == 0:
        m = N // n_slots
        Kb = K_mid.view(n_slots, m, dk)
        Vb = V_mid.view(n_slots, m, dv)
        s = torch.einsum("gmd,d->gm", Kb, q0)
        lz = torch.logsumexp(s, dim=-1)
        p = torch.exp(s - lz[:, None])
        kb = torch.einsum("gm,gmd->gd", p, Kb)
        vb = torch.einsum("gm,gmd->gd", p, Vb)
        b = lz - torch.einsum("gd,d->g", kb, q0)
        return kb, vb, b
    edges = np.linspace(0, N, n_slots + 1, dtype=int)
    scores = K_mid @ q0
    Ks, Vs, bs = [], [], []
    for g in range(n_slots):
        i0, i1 = int(edges[g]), int(edges[g + 1])
        Kg, Vg, sg = K_mid[i0:i1], V_mid[i0:i1], scores[i0:i1]
        lz = torch.logsumexp(sg, dim=0)
        pg = torch.exp(sg - lz)
        kb = (pg[:, None] * Kg).sum(dim=0)
        vb = (pg[:, None] * Vg).sum(dim=0)
        Ks.append(kb)
        Vs.append(vb)
        bs.append(lz - torch.dot(kb, q0))
    return torch.stack(Ks, dim=0), torch.stack(Vs, dim=0), torch.stack(bs, dim=0)


def _rank1_svd_power_iter(C: torch.Tensor, n_iters: int = 16) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """
    Fast batched top-1 singular triplet (u, s, v) of C: (G, dv, dk) via pure GPU matmuls.
    Zero cuSOLVER sync overhead (~15x faster than batched torch.linalg.svd for small G!).
    Deterministic initialization from the column of maximum L2 norm per block.
    """
    # Pick deterministic best-norm column of C^T (i.e. row of C) as initial v
    col_norms = (C * C).sum(dim=1)  # (G, dk)
    best_c = col_norms.argmax(dim=-1)  # (G,)
    G, dv, dk = C.shape
    g_idx = torch.arange(G, device=C.device)
    u = C[g_idx, :, best_c]  # (G, dv)
    u_norm = torch.linalg.norm(u, dim=-1, keepdim=True)
    # Fallback deterministic unit vector if zero block
    u = torch.where(u_norm > 1e-12, u / u_norm.clamp_min(1e-12), torch.zeros_like(u))
    v = torch.zeros((G, dk), device=C.device, dtype=C.dtype)
    for _ in range(n_iters):
        v = torch.bmm(C.transpose(1, 2), u.unsqueeze(-1)).squeeze(-1)  # (G, dk)
        v_norm = torch.linalg.norm(v, dim=-1, keepdim=True)
        v = torch.where(v_norm > 1e-12, v / v_norm.clamp_min(1e-12), v)
        u = torch.bmm(C, v.unsqueeze(-1)).squeeze(-1)  # (G, dv)
        u_norm = torch.linalg.norm(u, dim=-1, keepdim=True)
        u = torch.where(u_norm > 1e-12, u / u_norm.clamp_min(1e-12), u)
    # Final singular value s = u^T C v
    Cv = torch.bmm(C, v.unsqueeze(-1)).squeeze(-1)
    s = (u * Cv).sum(dim=-1).clamp_min(0.0)
    return u, s, v


def _mma2c_even(
    K_mid: torch.Tensor,
    V_mid: torch.Tensor,
    q0: torch.Tensor,
    Q_ref: torch.Tensor,
    n_slots: int,
    norm_cap: float = 4.0,
    use_power_iter: bool = True,
):
    """
    Fast vectorized Theorem MMA.2c (2 virtual slots per block, empirical 4th-moment curvature gauge)
    with Audit §17.5 4x norm-cap centroid fallback!
    """
    N, dk = K_mid.shape
    dv = V_mid.shape[1]
    G = n_slots // 2
    assert n_slots == 2 * G and G >= 1
    m_max = math.ceil(N / G)
    if N == G * m_max:
        Kb = K_mid.view(G, m_max, dk)
        Vb = V_mid.view(G, m_max, dv)
        valid = torch.ones((G, m_max), dtype=torch.bool, device=K_mid.device)
    else:
        # Exact zero-Python-loop vectorized gather matching np.linspace(0, N, G + 1, dtype=int)!
        edges = np.linspace(0, N, G + 1, dtype=int)
        starts = torch.as_tensor(edges[:-1], device=K_mid.device, dtype=torch.long)
        counts = torch.as_tensor(np.diff(edges), device=K_mid.device, dtype=torch.long)
        m_max = int(counts.max().item())
        offs = torch.arange(m_max, device=K_mid.device, dtype=torch.long)[None, :]  # (1, m_max)
        valid = offs < counts[:, None]                                              # (G, m_max)
        idx = (starts[:, None] + offs).clamp_max(N - 1)                             # (G, m_max)
        Kb = K_mid[idx] * valid[:, :, None].to(K_mid.dtype)
        Vb = V_mid[idx] * valid[:, :, None].to(V_mid.dtype)

    scores = torch.einsum("gmd,d->gm", Kb, q0).masked_fill(~valid, -1e30)
    logZ = torch.logsumexp(scores, dim=-1)
    p = torch.exp(scores - logZ[:, None]).masked_fill(~valid, 0.0)
    kbar = torch.einsum("gm,gmd->gd", p, Kb)
    vbar = torch.einsum("gm,gmd->gd", p, Vb)
    Kc = (Kb - kbar[:, None, :]) * valid[:, :, None].to(K_mid.dtype)
    Vc = (Vb - vbar[:, None, :]) * valid[:, :, None].to(K_mid.dtype)

    sp = torch.sqrt(p.clamp_min(0.0))[:, :, None]
    C = torch.bmm((Vc * sp).transpose(1, 2), Kc * sp)  # (G, dv, dk)
    if use_power_iter:
        u0, s0, v0 = _rank1_svd_power_iter(C, n_iters=8)
        s0_sqrt = torch.sqrt(s0.clamp_min(0.0))
        a = u0 * s0_sqrt[:, None]
        k = v0 * s0_sqrt[:, None]
    else:
        U, s, Vh = torch.linalg.svd(C, full_matrices=False)
        s0_sqrt = torch.sqrt(s[:, 0].clamp_min(0.0))
        a = U[:, :, 0] * s0_sqrt[:, None]
        k = Vh[:, 0, :] * s0_sqrt[:, None]

    # Empirical 4th-moment curvature gauge (Theorem MMA.2c) — 64 subsampled queries for speed
    D = Q_ref - q0[None, :]
    if D.shape[0] > 64:
        idx_d = torch.linspace(0, D.shape[0] - 1, 64, device=D.device).long()
        D = D[idx_d]
    t = torch.einsum("gk,nk->gn", k, D)
    proj = torch.einsum("gmk,nk->gmn", Kc, D)
    h = torch.einsum("gm,gmn->gn", p, proj * proj)
    num = (h * (t * t)).mean(dim=-1)
    den = (t ** 4).mean(dim=-1)
    rho = torch.where(den > 1e-12, num / den.clamp_min(1e-12), torch.zeros_like(den))

    bad = (~torch.isfinite(rho)) | (rho <= 1e-12)
    rho_safe = torch.where(bad, torch.ones_like(rho), rho)
    sr = torch.sqrt(rho_safe)
    K_cand = torch.stack([kbar + k * sr[:, None], kbar - k * sr[:, None]], dim=1)
    V_cand = torch.stack([vbar + a / sr[:, None], vbar - a / sr[:, None]], dim=1)

    k_orig_max = torch.linalg.norm(Kb, dim=-1).masked_fill(~valid, 0.0).max(dim=-1).values.clamp_min(1e-8)
    v_orig_max = torch.linalg.norm(Vb, dim=-1).masked_fill(~valid, 0.0).max(dim=-1).values.clamp_min(1e-8)
    k_new_max = torch.linalg.norm(K_cand, dim=-1).max(dim=-1).values
    v_new_max = torch.linalg.norm(V_cand, dim=-1).max(dim=-1).values
    fb = bad | (~torch.isfinite(k_new_max)) | (~torch.isfinite(v_new_max)) | (k_new_max > norm_cap * k_orig_max) | (v_new_max > norm_cap * v_orig_max)

    K_out = torch.where(fb[:, None, None], torch.stack([kbar, kbar], dim=1), K_cand)
    V_out = torch.where(fb[:, None, None], torch.stack([vbar, vbar], dim=1), V_cand)
    b_out = logZ[:, None] - math.log(2.0) - torch.einsum("gbd,d->gb", K_out, q0)
    return K_out.reshape(2 * G, dk), V_out.reshape(2 * G, dv), b_out.reshape(2 * G), float(fb.float().mean().item())


def _mit_nnls_pg(M: torch.Tensor, y: torch.Tensor, iters: int = 0, min_val: float = 1e-12, upper_bound: Optional[float] = None):
    """Exact replica of MIT arXiv:2602.16284 CompactionAlgorithm._nnls_pg (mit_base.py L500-605)."""
    n, t = M.shape
    try:
        B = torch.linalg.lstsq(M, y.unsqueeze(1)).solution.squeeze(1)
        if not torch.isfinite(B).all():
            raise RuntimeError("nonfinite")
    except Exception:
        lam = 1e-6
        if n < t:
            MMt = M @ M.T
            MMt = 0.5 * (MMt + MMt.T)
            MMt.diagonal().add_(lam)
            B = M.T @ torch.linalg.solve(MMt, y)
        else:
            MtM = M.T @ M
            MtM = 0.5 * (MtM + MtM.T)
            MtM.diagonal().add_(lam)
            B = torch.linalg.solve(MtM, M.T @ y)
    B = B.clamp(min=min_val)
    if upper_bound is not None:
        B = B.clamp(max=upper_bound)
    if iters <= 0:
        return B
    # Power iteration for spectral norm (exact MIT mit_base.py L569-598, deterministic init)
    u = torch.ones(t, device=M.device, dtype=M.dtype)
    u = u / (u.norm() + 1e-12)
    for _ in range(3):
        v = M @ u
        if v.norm() == 0:
            break
        v = v / v.norm()
        u = M.T @ v
        if u.norm() == 0:
            break
        u = u / u.norm()
    sigma = (u @ (M.T @ (M @ u))).sqrt().clamp_min(1e-6)
    eta = 1.0 / (sigma ** 2).clamp_min(1e-6)
    for _ in range(iters):
        grad = M.T @ (M @ B - y)
        B = (B - eta * grad).clamp(min=min_val)
        if upper_bound is not None:
            B = B.clamp(max=upper_bound)
    return B


def _mit_am_gpu(
    K_mid: torch.Tensor,
    V_mid: torch.Tensor,
    Q_ref: torch.Tensor,
    n_slots: int,
    score_mode: str = "max",
    nnls_iters: int = 0,
    min_b: float = 1e-12,
    max_b: Optional[float] = 1e6,
    c2_ridge_lam: float = 0.0,
):
    """
    Faithful GPU implementation of MIT arXiv:2602.16284 `HighestAttentionKeysCompaction`
    (from audited `mit_highest_attention_keys.py` & `mit_base.py`).
    NOTE: Even with c2_ridge_lam > 0, MIT shrinks C2 toward ZERO (not V_sel)!
    """
    logits_full = Q_ref @ K_mid.T
    row_max = logits_full.max(dim=-1, keepdim=True).values
    exp_full = torch.exp(logits_full - row_max)
    sum_exp = exp_full.sum(dim=-1, keepdim=True)
    attn_full = exp_full / sum_exp

    if score_mode == "rms":
        key_scores = torch.sqrt((attn_full ** 2).mean(dim=0))
    elif score_mode == "max":
        key_scores = attn_full.max(dim=0).values
    else:
        key_scores = attn_full.mean(dim=0)

    top_idx = torch.topk(key_scores, n_slots, largest=True).indices
    K_sel = K_mid[top_idx]

    M = exp_full[:, top_idx]
    target = sum_exp.squeeze(-1)
    B_sol = _mit_nnls_pg(M, target, iters=nnls_iters, min_val=min_b, upper_bound=max_b)
    beta = torch.log(B_sol)

    Y_ref = attn_full @ V_mid
    X = torch.softmax((Q_ref @ K_sel.T) + beta[None, :], dim=-1)
    n, t = X.shape

    if c2_ridge_lam == 0.0:
        try:
            V_hat = torch.linalg.lstsq(X, Y_ref).solution
            if not torch.isfinite(V_hat).all():
                raise RuntimeError("nonfinite")
        except Exception:
            lam = 1e-6
            if n < t:
                G_d = X @ X.T + lam * torch.eye(n, device=K_mid.device, dtype=K_mid.dtype)
                V_hat = X.T @ torch.linalg.solve(G_d, Y_ref)
            else:
                G_p = X.T @ X + lam * torch.eye(t, device=K_mid.device, dtype=K_mid.dtype)
                V_hat = torch.linalg.solve(G_p, X.T @ Y_ref)
    else:
        lam = c2_ridge_lam
        if n < t:
            G_d = X @ X.T + lam * torch.eye(n, device=K_mid.device, dtype=K_mid.dtype)
            V_hat = X.T @ torch.linalg.solve(G_d, Y_ref)
        else:
            G_p = X.T @ X + lam * torch.eye(t, device=K_mid.device, dtype=K_mid.dtype)
            V_hat = torch.linalg.solve(G_p, X.T @ Y_ref)
    return K_sel, V_hat, beta


def _pa_am_head(
    K_mid: torch.Tensor,
    V_mid: torch.Tensor,
    Q_ref: torch.Tensor,
    n_slots: int,
    lam_b: float = 0.02,
    lam_v: float = 0.02,
    score_mode: str = "max",
    b_clip: Tuple[float, float] = (0.1, 20.0),
):
    """
    Theorem MMA.10b — Prior-Anchored Dual-Ridge Attention Matching (PA-AM):
      Anchors BOTH mass multipliers B to B0 = 1 (beta = 0) AND values V to V0 = V_sel,
      using scale-invariant row-normalized attention mass M_norm = attn_full[:, top_idx].
      On every direction in ker(M_norm) or ker(X), PA-AM preserves exact unmodified
      retained-token keys/values (B=1, V=V_sel) instead of collapsing to 0!
    """
    logits_full = Q_ref @ K_mid.T
    attn_full = torch.softmax(logits_full, dim=-1)

    if score_mode == "rms":
        key_scores = torch.sqrt((attn_full ** 2).mean(dim=0))
    elif score_mode == "max":
        key_scores = attn_full.max(dim=0).values
    else:
        key_scores = attn_full.mean(dim=0)

    top_idx = torch.topk(key_scores, n_slots, largest=True).indices
    K_sel = K_mid[top_idx]
    V_sel = V_mid[top_idx]

    M = attn_full[:, top_idx]  # (n, t), row sum <= 1
    n, t = M.shape
    ones_t = torch.ones(t, device=K_mid.device, dtype=K_mid.dtype)
    ones_n = torch.ones(n, device=K_mid.device, dtype=K_mid.dtype)
    res_b = ones_n - (M @ ones_t)
    if n <= t:
        G_b = M @ M.T + lam_b * torch.eye(n, device=K_mid.device, dtype=K_mid.dtype)
        B_hat = ones_t + M.T @ torch.linalg.solve(G_b, res_b)
    else:
        G_b = M.T @ M + lam_b * torch.eye(t, device=K_mid.device, dtype=K_mid.dtype)
        B_hat = ones_t + torch.linalg.solve(G_b, M.T @ res_b)
    B_hat = B_hat.clamp(min=b_clip[0], max=b_clip[1])
    beta = torch.log(B_hat)

    Y_ref = attn_full @ V_mid
    X = torch.softmax((Q_ref @ K_sel.T) + beta[None, :], dim=-1)
    if n <= t:
        G_v = X @ X.T + lam_v * torch.eye(n, device=K_mid.device, dtype=K_mid.dtype)
        V_hat = V_sel + X.T @ torch.linalg.solve(G_v, Y_ref - X @ V_sel)
    else:
        G_v = X.T @ X + lam_v * torch.eye(t, device=K_mid.device, dtype=K_mid.dtype)
        V_hat = V_sel + torch.linalg.solve(G_v, X.T @ (Y_ref - X @ V_sel))
    return K_sel, V_hat, beta


def _nbac_pa_head(
    K_mid: torch.Tensor,
    V_mid: torch.Tensor,
    q0: torch.Tensor,
    Q_ref: torch.Tensor,
    n_slots: int,
    needle_frac: float = 0.85,
    score_mode: str = "max",
    tail_mode: str = "curvature",
    pa_refine: bool = True,
    lam_v: float = 0.05,
    use_power_iter: bool = True,
):
    """
    Theorem MMA.11 + MMA.2c + MMA.10b:
      `needle_frac` exact needles (max or rms scored) + `(1 - needle_frac)` virtual tail slots
      (MMA.2c empirical 4th-moment curvature gauge or mass-corrected centroid), optionally followed
      by Theorem MMA.10b prior-anchored value refinement around V_c!
    """
    logits_full = Q_ref @ K_mid.T
    attn_full = torch.softmax(logits_full, dim=-1)
    if score_mode == "rms":
        w_score = torch.sqrt((attn_full ** 2).mean(dim=0))
    elif score_mode == "max":
        w_score = attn_full.max(dim=0).values
    else:
        w_score = attn_full.mean(dim=0)

    N = K_mid.shape[0]
    n_needles = int(round(n_slots * needle_frac))
    tail_slots = n_slots - n_needles
    if tail_mode == "curvature":
        if tail_slots < 2:
            tail_slots = 2
            n_needles = max(0, n_slots - 2)
        elif tail_slots % 2 == 1:
            n_needles += 1
            tail_slots -= 1

    top_idx = torch.topk(w_score, n_needles, largest=True).indices
    keep_mask = torch.zeros(N, dtype=torch.bool, device=K_mid.device)
    keep_mask[top_idx] = True
    tail_idx = torch.nonzero(~keep_mask, as_tuple=False).squeeze(-1)

    K_keep, V_keep = K_mid[top_idx], V_mid[top_idx]
    b_keep = torch.zeros(n_needles, device=K_mid.device, dtype=K_mid.dtype)
    K_tail, V_tail = K_mid[tail_idx], V_mid[tail_idx]

    fb = 0.0
    if tail_slots == 0 or K_tail.shape[0] == 0:
        K_c, V_c, b_c = K_keep, V_keep, b_keep
    else:
        if tail_mode == "centroid":
            Kt, Vt, bt = _centroid_mass_even(K_tail, V_tail, q0, tail_slots)
        elif tail_mode == "curvature":
            Kt, Vt, bt, fb = _mma2c_even(K_tail, V_tail, q0, Q_ref, tail_slots, use_power_iter=use_power_iter)
        else:
            raise ValueError(tail_mode)
        K_c = torch.cat([K_keep, Kt], dim=0)
        V_c = torch.cat([V_keep, Vt], dim=0)
        b_c = torch.cat([b_keep, bt], dim=0)

    if pa_refine:
        Y_ref = attn_full @ V_mid
        X = torch.softmax((Q_ref @ K_c.T) + b_c[None, :], dim=-1)
        n, t = X.shape
        if n <= t:
            G_v = X @ X.T + lam_v * torch.eye(n, device=K_mid.device, dtype=K_mid.dtype)
            V_c = V_c + X.T @ torch.linalg.solve(G_v, Y_ref - X @ V_c)
        else:
            G_v = X.T @ X + lam_v * torch.eye(t, device=K_mid.device, dtype=K_mid.dtype)
            V_c = V_c + torch.linalg.solve(G_v, X.T @ (Y_ref - X @ V_c))
    return K_c, V_c, b_c, fb


def _compute_rg(K_mid: torch.Tensor, Q_ref: torch.Tensor, q0: torch.Tensor) -> float:
    """Theorem MMA.8 zero-cost shift-invariant block logit span R_g(delta_pref)."""
    mid_len, dk = K_mid.shape
    G_blk = max(1, min(80, mid_len // 8))
    usable = G_blk * (mid_len // G_blk)
    Kb_chk = K_mid[:usable].view(G_blk, mid_len // G_blk, dk)
    D_p = Q_ref - q0[None, :]
    if D_p.shape[0] > 128:
        D_p = D_p[torch.linspace(0, D_p.shape[0] - 1, 128, device=D_p.device).long()]
    d_log = torch.einsum("gmk,nk->gnm", Kb_chk, D_p)
    return float((d_log.max(dim=-1).values - d_log.min(dim=-1).values).median().item())


def compact_all_layers(
    captured: Dict[int, Dict[str, torch.Tensor]],
    method: str,
    sink_len: int,
    recent_len: int,
    mid_slots: int,
    rg_thresh: float = 8.0,
    query_mode: str = "recent",
    max_ref_queries: int = 512,
    device: str = "cuda",
    use_power_iter: bool = True,
    offload_out: bool = False,
) -> Tuple[Dict[int, Tuple[torch.Tensor, torch.Tensor, Optional[torch.Tensor]]], Dict[str, float]]:
    """
    Compact EVERY layer and EVERY physical KV head simultaneously!
    query_mode:
      - 'recent'          : strictly causal online queries from the recent window [T - recent_len : T]
      - 'context_prefill' : MIT arXiv:2602.16284 context_prefill mode (queries sampled across [sink_len : T],
                            subsampled evenly to <= max_ref_queries per physical KV head)
    """
    num_layers = len(captured)
    compacted = {}
    t0 = time.perf_counter()
    fb_list = []
    routed_tropical = 0
    total_kv_heads = 0

    for l in range(num_layers):
        entry = captured[l]
        K_l_raw = entry["K"].to(device=device, dtype=torch.float32)
        V_l = entry["V"].to(device=device, dtype=torch.float32)
        sc = entry["scale"]
        orig_dtype = entry["K"].dtype

        H_kv, T, dk = K_l_raw.shape
        H_q = entry.get("H_q", entry["Q"].shape[0] if "Q" in entry else H_kv)
        grp = H_q // H_kv
        mid_start = sink_len
        mid_end = T - recent_len
        mid_len = mid_end - mid_start
        assert mid_len > mid_slots > 0, f"Invalid mid_len={mid_len}, mid_slots={mid_slots}"

        if method == "full_kv":
            compacted[l] = (entry["K"], entry["V"], None)
            continue

        has_split_q = "Q_recent" in entry
        if has_split_q:
            Q_rec_l = entry["Q_recent"].to(device=device, dtype=torch.float32)
            Q_ctx_l = entry["Q_ctx"].to(device=device, dtype=torch.float32)
        else:
            Q_l = entry["Q"].to(device=device, dtype=torch.float32)

        K_l = K_l_raw * sc
        K_out_list, V_out_list, b_out_list = [], [], []

        for h in range(H_kv):
            total_kv_heads += 1
            if has_split_q:
                if query_mode == "recent":
                    Q_grp_r = Q_rec_l[h * grp : (h + 1) * grp]
                    Q_ref = Q_grp_r[:, -recent_len:, :].reshape(-1, dk)
                    q0 = Q_grp_r[:, -min(32, Q_grp_r.shape[1]) :, :].reshape(-1, dk).mean(dim=0)
                elif query_mode == "context_prefill":
                    Q_grp_c = Q_ctx_l[h * grp : (h + 1) * grp]
                    Q_ref = Q_grp_c.reshape(-1, dk)
                    q0 = Q_ref.mean(dim=0)
                else:
                    raise ValueError(f"Unknown query_mode: {query_mode}")
            else:
                Q_grp = Q_l[h * grp : (h + 1) * grp]  # (grp, T, dk)
                if query_mode == "recent":
                    Q_ref = Q_grp[:, mid_end:T, :].reshape(-1, dk)
                    q0 = Q_grp[:, max(mid_end, T - 32) : T, :].reshape(-1, dk).mean(dim=0)
                elif query_mode == "context_prefill":
                    Q_all = Q_grp[:, mid_start:T, :].reshape(-1, dk)
                    if Q_all.shape[0] > max_ref_queries:
                        idx_q = torch.linspace(0, Q_all.shape[0] - 1, max_ref_queries, device=Q_all.device).long()
                        Q_ref = Q_all[idx_q]
                    else:
                        Q_ref = Q_all
                    q0 = Q_ref.mean(dim=0)
                else:
                    raise ValueError(f"Unknown query_mode: {query_mode}")

            if Q_ref.shape[0] > max_ref_queries:
                idx_q = torch.linspace(0, Q_ref.shape[0] - 1, max_ref_queries, device=Q_ref.device).long()
                Q_ref = Q_ref[idx_q]

            Kh, Vh = K_l[h], V_l[h]
            K_sink, V_sink = Kh[:sink_len], Vh[:sink_len]
            K_mid, V_mid = Kh[mid_start:mid_end], Vh[mid_start:mid_end]
            K_rec, V_rec = Kh[mid_end:T], Vh[mid_end:T]

            if method == "streaming_recency":
                Km = K_mid[-mid_slots:]
                Vm = V_mid[-mid_slots:]
                bm = torch.zeros(mid_slots, device=Kh.device, dtype=Kh.dtype)
            elif method == "attn_topk_max":
                w_max = torch.softmax(Q_ref @ K_mid.T, dim=-1).max(dim=0).values
                idx = torch.topk(w_max, mid_slots, largest=True).indices
                Km, Vm = K_mid[idx], V_mid[idx]
                bm = torch.zeros(mid_slots, device=Kh.device, dtype=Kh.dtype)
            elif method == "attn_topk_rms":
                att = torch.softmax(Q_ref @ K_mid.T, dim=-1)
                w_rms = torch.sqrt((att ** 2).mean(dim=0))
                idx = torch.topk(w_rms, mid_slots, largest=True).indices
                Km, Vm = K_mid[idx], V_mid[idx]
                bm = torch.zeros(mid_slots, device=Kh.device, dtype=Kh.dtype)
            elif method == "mit_am_default":
                Km, Vm, bm = _mit_am_gpu(K_mid, V_mid, Q_ref, mid_slots, score_mode="max", nnls_iters=0, min_b=1e-12, max_b=1e6, c2_ridge_lam=0.0)
            elif method == "mit_am_rms_pg2":
                Km, Vm, bm = _mit_am_gpu(K_mid, V_mid, Q_ref, mid_slots, score_mode="rms", nnls_iters=2, min_b=0.05, max_b=20.0, c2_ridge_lam=0.0)
            elif method == "mit_am_rms_ridge0":
                Km, Vm, bm = _mit_am_gpu(K_mid, V_mid, Q_ref, mid_slots, score_mode="rms", nnls_iters=2, min_b=0.05, max_b=20.0, c2_ridge_lam=0.02)
            elif method == "pa_am_max":
                Km, Vm, bm = _pa_am_head(K_mid, V_mid, Q_ref, mid_slots, lam_b=0.02, lam_v=0.02, score_mode="max")
            elif method == "pa_am_rms":
                Km, Vm, bm = _pa_am_head(K_mid, V_mid, Q_ref, mid_slots, lam_b=0.02, lam_v=0.02, score_mode="rms")
            elif method == "max_nbac85_cent":
                Km, Vm, bm, _ = _nbac_pa_head(K_mid, V_mid, q0, Q_ref, mid_slots, 0.85, "max", "centroid", False)
            elif method == "max_nbac85_curv":
                Km, Vm, bm, fb = _nbac_pa_head(K_mid, V_mid, q0, Q_ref, mid_slots, 0.85, "max", "curvature", False, use_power_iter=use_power_iter)
                fb_list.append(fb)
            elif method == "max_nbac85_curv_pa":
                Km, Vm, bm, fb = _nbac_pa_head(K_mid, V_mid, q0, Q_ref, mid_slots, 0.85, "max", "curvature", True, lam_v=0.05, use_power_iter=use_power_iter)
                fb_list.append(fb)
            elif method == "rg_pa_nbac85":
                rg_val = _compute_rg(K_mid, Q_ref, q0)
                if rg_val > rg_thresh:
                    routed_tropical += 1
                    Km, Vm, bm = _pa_am_head(K_mid, V_mid, Q_ref, mid_slots, lam_b=0.02, lam_v=0.02, score_mode="max")
                else:
                    Km, Vm, bm, fb = _nbac_pa_head(K_mid, V_mid, q0, Q_ref, mid_slots, 0.85, "max", "curvature", True, lam_v=0.05, use_power_iter=use_power_iter)
                    fb_list.append(fb)
            elif method == "rg_pa_nbac85_rms":
                rg_val = _compute_rg(K_mid, Q_ref, q0)
                if rg_val > rg_thresh:
                    routed_tropical += 1
                    Km, Vm, bm = _pa_am_head(K_mid, V_mid, Q_ref, mid_slots, lam_b=0.02, lam_v=0.02, score_mode="rms")
                else:
                    Km, Vm, bm, fb = _nbac_pa_head(K_mid, V_mid, q0, Q_ref, mid_slots, 0.85, "rms", "curvature", True, lam_v=0.05, use_power_iter=use_power_iter)
                    fb_list.append(fb)
            else:
                raise ValueError(f"Unknown method: {method}")

            K_head = torch.cat([K_sink, Km, K_rec], dim=0) / sc
            V_head = torch.cat([V_sink, Vm, V_rec], dim=0)
            b_head = torch.cat([
                torch.zeros(sink_len, device=Kh.device, dtype=Kh.dtype),
                bm,
                torch.zeros(recent_len, device=Kh.device, dtype=Kh.dtype),
            ], dim=0)
            K_out_list.append(K_head.to(orig_dtype))
            V_out_list.append(V_head.to(orig_dtype))
            b_out_list.append(b_head.to(orig_dtype))

        K_layer = torch.stack(K_out_list, dim=0)
        V_layer = torch.stack(V_out_list, dim=0)
        b_layer = None if method in ("streaming_recency", "attn_topk_max", "attn_topk_rms") else torch.stack(b_out_list, dim=0)
        if offload_out:
            K_layer = K_layer.cpu()
            V_layer = V_layer.cpu()
            if b_layer is not None:
                b_layer = b_layer.cpu()
        compacted[l] = (K_layer, V_layer, b_layer)

    if torch.cuda.is_available():
        torch.cuda.synchronize()
    stats = {
        "compress_ms_total": round((time.perf_counter() - t0) * 1e3, 2),
        "fallback_pct": round(float(np.mean(fb_list) * 100.0), 2) if fb_list else 0.0,
        "tropical_pct": round(100.0 * routed_tropical / max(total_kv_heads, 1), 2),
    }
    return compacted, stats


@torch.no_grad()
def eval_continuation_nll(model, prefix_len: int, cont_ids: torch.Tensor, compacted_layers):
    """Evaluate exact end-to-end NLL on cont_ids[1:] predicted by cont_ids[:-1] over compacted cache."""
    T_cont = cont_ids.shape[1]
    pos_ids = torch.arange(prefix_len, prefix_len + T_cont, device=cont_ids.device).unsqueeze(0)
    with InjectCompactedCacheSDPA(compacted_layers):
        out = model(input_ids=cont_ids, position_ids=pos_ids, use_cache=False)
    logits = out.logits[0, :-1, :].float()
    targets = cont_ids[0, 1:]
    nll = float(F.cross_entropy(logits, targets, reduction="mean").item())
    return nll, logits


@torch.no_grad()
def eval_mcq_letter_logits(
    model,
    prefix_len: int,
    question_ids: torch.Tensor,
    letter_token_ids: List[int],
    compacted_layers,
) -> Tuple[int, List[float]]:
    """
    Single forward pass over a formatted 4-way MCQ prompt (A/B/C/D) attending to `compacted_layers`!
    Returns predicted 1-indexed choice (1..4) and the 4 letter logits at the final prompt position.
    """
    T_q = question_ids.shape[1]
    pos_ids = torch.arange(prefix_len, prefix_len + T_q, device=question_ids.device).unsqueeze(0)
    with InjectCompactedCacheSDPA(compacted_layers):
        out = model(input_ids=question_ids, position_ids=pos_ids, use_cache=False)
    last_logits = out.logits[0, -1, :].float()
    scores = [float(last_logits[tid].item()) for tid in letter_token_ids]
    pred_1idx = int(np.argmax(scores)) + 1
    return pred_1idx, scores


@torch.no_grad()
def verify_full_kv_parity(model, full_ids: torch.Tensor, prefix_len: int, num_layers: int, num_kv_heads: int):
    """Verify InjectCompactedCacheSDPA(full_kv) matches standard full-sequence forward pass EXACTLY!"""
    prefix_ids = full_ids[:, :prefix_len]
    cont_ids = full_ids[:, prefix_len:]
    out_direct = model(input_ids=full_ids, use_cache=False)
    logits_direct = out_direct.logits[0, prefix_len:-1, :].float()
    targets = cont_ids[0, 1:]
    nll_direct = float(F.cross_entropy(logits_direct, targets, reduction="mean").item())

    with CaptureAllLayersSDPA(num_layers, num_kv_heads, offload_cpu=False) as cap:
        _ = model(input_ids=prefix_ids, use_cache=False)
    comp_full = {l: (cap.captured[l]["K"], cap.captured[l]["V"], None) for l in range(num_layers)}
    nll_inject, logits_inject = eval_continuation_nll(model, prefix_len, cont_ids, comp_full)

    max_logit_err = float((logits_direct - logits_inject).abs().max().item())
    nll_err = abs(nll_direct - nll_inject)
    return {"nll_direct": nll_direct, "nll_inject": nll_inject, "nll_err": nll_err, "max_logit_err": max_logit_err}
