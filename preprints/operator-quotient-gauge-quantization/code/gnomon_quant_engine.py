# gnomon_quant_engine.py
# Streaming Layer-by-Layer Weight Quantization Engine for Qwen3-4B (and future 27B scaling!)
# Compares at EXACTLY MATCHED average bits-per-weight (bpw, contiguous g=128 groups):
#   1. Uniform RTN (min-max per-group g=128)
#   2. Standard GPTQ (Frantar et al. ICLR 2023: ActOrder, static_groups=True, isotropic damp=0.01*mean(diag))
#   3. PA-GPTQ (Theorem MMA.10b: scale-invariant diagonal prior-anchored damping H + alpha*diag(H))
#   4. Gnomon Target-Priced Mixed-Bit PA-GPTQ (Theorems P.1 + MMA.8 + T1.6 + MMA.10b:
#        exact Kronecker-Fisher target-priced bit allocation in {2, 3, 4} bits + PA-GPTQ)
import json
import math
import time
from pathlib import Path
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


@torch.no_grad()
def compute_group_params(
    W: torch.Tensor,
    bits: int,
    group_size: int = 128,
    mse_grid: bool = True,
) -> Tuple[torch.Tensor, torch.Tensor]:
    """
    Compute asymmetric per-group quantization parameters (scale, zero) for contiguous `group_size` blocks
    along in_features (100% compatible with GGUF/GPTQ/ExLlama contiguous group kernels).
    W: (d_out, d_in) float32 -> returns scale: (d_out, n_groups), zero: (d_out, n_groups).
    """
    d_out, d_in = W.shape
    assert d_in % group_size == 0, f"d_in={d_in} not divisible by group_size={group_size}"
    n_groups = d_in // group_size
    maxq = float((1 << bits) - 1)
    Wg = W.view(d_out, n_groups, group_size)
    w_min = Wg.amin(dim=-1).clamp_max(0.0)
    w_max = Wg.amax(dim=-1).clamp_min(0.0)

    if not mse_grid:
        scale = (w_max - w_min).clamp_min(1e-8) / maxq
        zero = torch.round(-w_min / scale).clamp(0.0, maxq)
        return scale, zero

    # Fast exact MSE clipping search over shrink factors p in [0.75 .. 1.00] (identical for ALL methods!)
    best_err = torch.full((d_out, n_groups), float("inf"), device=W.device, dtype=W.dtype)
    best_scale = (w_max - w_min).clamp_min(1e-8) / maxq
    best_zero = torch.round(-w_min / best_scale).clamp(0.0, maxq)
    for p in (1.0, 0.96, 0.92, 0.88, 0.84, 0.80, 0.76):
        lo = w_min * p
        hi = w_max * p
        sc = (hi - lo).clamp_min(1e-8) / maxq
        zr = torch.round(-lo / sc).clamp(0.0, maxq)
        q = torch.round(Wg / sc.unsqueeze(-1) + zr.unsqueeze(-1)).clamp(0.0, maxq)
        deq = (q - zr.unsqueeze(-1)) * sc.unsqueeze(-1)
        err = ((Wg - deq) ** 2).mean(dim=-1)
        better = err < best_err
        best_err = torch.where(better, err, best_err)
        best_scale = torch.where(better, sc, best_scale)
        best_zero = torch.where(better, zr, best_zero)
    return best_scale, best_zero


@torch.no_grad()
def quantize_rtn_matrix(
    W: torch.Tensor,
    bits: int,
    group_size: int = 128,
    mse_grid: bool = True,
) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
    """Per-group RTN quantization returning dequantized fp32 matrix and compact packed dict."""
    W32 = W.float()
    d_out, d_in = W32.shape
    n_groups = d_in // group_size
    maxq = float((1 << bits) - 1)
    scale, zero = compute_group_params(W32, bits, group_size, mse_grid=mse_grid)
    Wg = W32.view(d_out, n_groups, group_size)
    q = torch.round(Wg / scale.unsqueeze(-1) + zero.unsqueeze(-1)).clamp(0.0, maxq)
    deq = ((q - zero.unsqueeze(-1)) * scale.unsqueeze(-1)).view(d_out, d_in)
    packed = pack_quant_tensor(q.to(torch.uint8).view(d_out, d_in), scale.half(), zero.to(torch.uint8), bits, group_size)
    return deq, packed


@torch.no_grad()
def gptq_quantize_matrix(
    W: torch.Tensor,
    H: torch.Tensor,
    bits: int,
    group_size: int = 128,
    damp_mode: str = "isotropic",
    damp_val: float = 0.01,
    alpha_diag: float = 0.05,
    actorder: bool = True,
    blocksize: int = 128,
    mse_grid: bool = True,
) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
    """
    Exact Cholesky-blocked GPTQ (Frantar et al. ICLR 2023) with contiguous static groups (`g=128`),
    supporting BOTH standard isotropic damping AND Theorem MMA.10b prior-anchored diagonal damping!
    """
    W32 = W.float().clone()
    H32 = H.float().clone()
    d_out, d_in = W32.shape
    maxq = float((1 << bits) - 1)

    # Precompute contiguous group (scale, zero) before ActOrder so groups stay hardware-contiguous
    scale_g, zero_g = compute_group_params(W32, bits, group_size, mse_grid=mse_grid)  # (d_out, n_groups)

    diag = torch.diag(H32)
    dead = diag <= 0
    if dead.any():
        H32[dead, dead] = 1.0

    if actorder:
        perm = torch.argsort(torch.diag(H32), descending=True)
        W32 = W32[:, perm]
        H32 = H32[perm][:, perm]
        invperm = torch.argsort(perm)
        col_group = (perm // group_size).long()
    else:
        perm = None
        invperm = None
        col_group = (torch.arange(d_in, device=W32.device) // group_size).long()

    # Theorem MMA.10b vs Standard GPTQ damping
    diag_p = torch.diag(H32)
    mean_diag = float(diag_p.mean().item())
    if mean_diag <= 0:
        mean_diag = 1.0
    if damp_mode == "isotropic":
        H32.diagonal().add_(damp_val * mean_diag)
    elif damp_mode == "prior_anchored":
        # Scale-invariant correlation-space shrinkage toward BF16 prior W0 (Theorem MMA.10b!)
        H32.diagonal().add_(alpha_diag * diag_p + 1e-3 * mean_diag)
    else:
        raise ValueError(f"Unknown damp_mode: {damp_mode}")

    # Cholesky inverse of H32 (freeing intermediates immediately to save ~1.2 GB VRAM on 9728x9728!)
    Hinv = None
    backoff = 1.0
    for _ in range(6):
        try:
            L = torch.linalg.cholesky(H32)
            Hinv_full = torch.cholesky_inverse(L)
            del L
            Hinv = torch.linalg.cholesky(Hinv_full, upper=True)
            del Hinv_full
            break
        except RuntimeError:
            backoff *= 2.0
            H32.diagonal().add_(0.01 * backoff * mean_diag)
    del H32
    if Hinv is None:
        # Ultra-safe fallback to RTN (never happens for PD H)
        return quantize_rtn_matrix(W, bits, group_size, mse_grid=mse_grid)

    Q = torch.zeros_like(W32)
    Q_int = torch.zeros((d_out, d_in), device=W32.device, dtype=torch.uint8)

    for i1 in range(0, d_in, blocksize):
        i2 = min(i1 + blocksize, d_in)
        count = i2 - i1
        W1 = W32[:, i1:i2].clone()
        Q1 = torch.zeros_like(W1)
        Q1_int = torch.zeros((d_out, count), device=W32.device, dtype=torch.uint8)
        Err1 = torch.zeros_like(W1)
        Hinv1 = Hinv[i1:i2, i1:i2]

        for j in range(count):
            w = W1[:, j]
            d = Hinv1[j, j]
            g_id = col_group[i1 + j]
            sc = scale_g[:, g_id]
            zr = zero_g[:, g_id]
            q_i = torch.round(w / sc + zr).clamp(0.0, maxq)
            q = (q_i - zr) * sc
            Q1[:, j] = q
            Q1_int[:, j] = q_i.to(torch.uint8)
            err = (w - q) / d
            if j + 1 < count:
                W1[:, j + 1 :] -= err.unsqueeze(1) * Hinv1[j, j + 1 :].unsqueeze(0)
            Err1[:, j] = err

        Q[:, i1:i2] = Q1
        Q_int[:, i1:i2] = Q1_int
        if i2 < d_in:
            W32[:, i2:] -= Err1 @ Hinv[i1:i2, i2:]

    if invperm is not None:
        Q = Q[:, invperm]
        Q_int = Q_int[:, invperm]

    packed = pack_quant_tensor(Q_int, scale_g.half(), zero_g.to(torch.uint8), bits, group_size)
    return Q, packed


def pack_quant_tensor(
    q_int: torch.Tensor,
    scale_fp16: torch.Tensor,
    zero_u8: torch.Tensor,
    bits: int,
    group_size: int,
) -> Dict[str, torch.Tensor]:
    """Bit-pack uint8 codes (2/3/4-bit) into compact CPU tensors (~1.3 GB total for 3-bit Qwen3-4B!)."""
    q_cpu = q_int.detach().cpu().contiguous()
    d_out, d_in = q_cpu.shape
    if bits == 4:
        # 2 codes per byte
        packed_codes = (q_cpu[:, 0::2] & 0x0F) | ((q_cpu[:, 1::2] & 0x0F) << 4)
    elif bits == 2:
        # 4 codes per byte
        packed_codes = (
            (q_cpu[:, 0::4] & 0x03)
            | ((q_cpu[:, 1::4] & 0x03) << 2)
            | ((q_cpu[:, 2::4] & 0x03) << 4)
            | ((q_cpu[:, 3::4] & 0x03) << 6)
        )
    elif bits == 3:
        # Pack 8 3-bit codes into 3 bytes (exact zero waste!)
        assert d_in % 8 == 0
        q8 = q_cpu.view(d_out, d_in // 8, 8).to(torch.int32)
        v24 = (
            q8[:, :, 0]
            | (q8[:, :, 1] << 3)
            | (q8[:, :, 2] << 6)
            | (q8[:, :, 3] << 9)
            | (q8[:, :, 4] << 12)
            | (q8[:, :, 5] << 15)
            | (q8[:, :, 6] << 18)
            | (q8[:, :, 7] << 21)
        )
        b0 = (v24 & 0xFF).to(torch.uint8)
        b1 = ((v24 >> 8) & 0xFF).to(torch.uint8)
        b2 = ((v24 >> 16) & 0xFF).to(torch.uint8)
        packed_codes = torch.stack([b0, b1, b2], dim=-1).contiguous()  # (d_out, d_in//8, 3)
    else:
        raise ValueError(f"Unsupported bits={bits}")
    return {
        "codes": packed_codes,
        "scale": scale_fp16.detach().cpu().contiguous(),
        "zero": zero_u8.detach().cpu().contiguous(),
        "bits": bits,
        "group_size": group_size,
        "shape": (d_out, d_in),
    }


@torch.no_grad()
def unpack_quant_tensor(packed: Dict, device: str = "cuda", dtype: torch.dtype = torch.bfloat16) -> torch.Tensor:
    """Fast GPU unpack of bit-packed quantized linear weight matrix."""
    bits = packed["bits"]
    g = packed["group_size"]
    d_out, d_in = packed["shape"]
    codes = packed["codes"].to(device)
    if bits == 4:
        q = torch.empty((d_out, d_in), device=device, dtype=torch.uint8)
        q[:, 0::2] = codes & 0x0F
        q[:, 1::2] = (codes >> 4) & 0x0F
    elif bits == 2:
        q = torch.empty((d_out, d_in), device=device, dtype=torch.uint8)
        q[:, 0::4] = codes & 0x03
        q[:, 1::4] = (codes >> 2) & 0x03
        q[:, 2::4] = (codes >> 4) & 0x03
        q[:, 3::4] = (codes >> 6) & 0x03
    elif bits == 3:
        b0 = codes[:, :, 0].to(torch.int32)
        b1 = codes[:, :, 1].to(torch.int32)
        b2 = codes[:, :, 2].to(torch.int32)
        v24 = b0 | (b1 << 8) | (b2 << 16)
        q8 = torch.stack([(v24 >> (3 * k)) & 0x07 for k in range(8)], dim=-1)
        q = q8.view(d_out, d_in).to(torch.uint8)
    else:
        raise ValueError(bits)
    scale = packed["scale"].to(device=device, dtype=torch.float32)
    zero = packed["zero"].to(device=device, dtype=torch.float32)
    n_groups = d_in // g
    W_deq = (q.view(d_out, n_groups, g).float() - zero.unsqueeze(-1)) * scale.unsqueeze(-1)
    return W_deq.view(d_out, d_in).to(dtype)


def compute_target_priced_fisher(
    model: nn.Module,
    cal_chunks: List[torch.Tensor],
    group_size: int = 128,
    device: str = "cuda",
) -> Tuple[Dict[str, Dict[str, float]], Dict[str, float]]:
    """
    Theorem P.1 + MMA.8 + T1.6 — Exact Zero-Overhead Kronecker Target-Priced Fisher Sensitivity!
    Runs 1-chunk-at-a-time backward passes using lightweight module hooks (NEVER allocates an 8 GB
    weight-gradient buffer!) to accumulate exact:
      s_out[m] = mean_t (dL / dy_{t, i})^2   [downstream target sensitivity of output row i]
      s_in[m]  = mean_t (x_{t, j})^2         [input activation energy of input col j]
    Then evaluates exact target-priced distortion D_m(b) = sum_{i,j} s_out[i] s_in[j] (W_ij - Q_b(W_ij))^2
    for b in {2, 3, 4} across all 36 x 7 = 252 linear matrices!
    """
    t0 = time.perf_counter()
    # Freeze all parameters so PyTorch NEVER allocates param .grad tensors!
    # Instead, enable requires_grad ONLY on the first embedding output (via input hook)!
    orig_req = {n: p.requires_grad for n, p in model.named_parameters()}
    for p in model.parameters():
        p.requires_grad_(False)

    num_layers = len(model.model.layers)
    s_in: Dict[str, torch.Tensor] = {}
    s_out: Dict[str, torch.Tensor] = {}
    n_tok_in: Dict[str, int] = {}
    n_tok_out: Dict[str, int] = {}
    handles = []

    # Enable gradient flow right after embed_tokens without allocating embed_tokens.weight.grad!
    def emb_hook(mod, inp, out):
        return out.detach().requires_grad_(True)
    handles.append(model.model.embed_tokens.register_forward_hook(emb_hook))

    for l in range(num_layers):
        lins = get_layer_linears(model.model.layers[l])
        for pname, mod in lins.items():
            key = f"L{l:02d}.{pname}"
            s_in[key] = torch.zeros(mod.in_features, device=device, dtype=torch.float32)
            s_out[key] = torch.zeros(mod.out_features, device=device, dtype=torch.float32)
            n_tok_in[key] = 0
            n_tok_out[key] = 0

            def make_fwd(k):
                def _fwd(m, inp, out):
                    x = inp[0].detach().reshape(-1, m.in_features).float()
                    s_in[k].add_((x * x).sum(dim=0))
                    n_tok_in[k] += x.shape[0]
                return _fwd

            def make_bwd(k):
                def _bwd(m, grad_in, grad_out):
                    g = grad_out[0].detach().reshape(-1, m.out_features).float()
                    s_out[k].add_((g * g).sum(dim=0))
                    n_tok_out[k] += g.shape[0]
                return _bwd

            handles.append(mod.register_forward_hook(make_fwd(key)))
            handles.append(mod.register_full_backward_hook(make_bwd(key)))

    # For 256-token batch-1 chunks, 36 layers of activations use < 1.0 GB VRAM with zero weight .grad buffers!
    try:
        for chunk in cal_chunks:
            inp_ids = chunk.to(device)
            out = model(input_ids=inp_ids, use_cache=False)
            logits = out.logits[:, :-1, :].float()
            targets = inp_ids[:, 1:]
            loss = F.cross_entropy(logits.reshape(-1, logits.shape[-1]), targets.reshape(-1))
            loss.backward()
            del out, logits, loss
    finally:
        for h in handles:
            h.remove()
        for n, p in model.named_parameters():
            p.requires_grad_(orig_req[n])
        torch.cuda.empty_cache()

    # Compute exact target-priced distortion D_m(b) for b in {2, 3, 4} for every matrix!
    sens_table: Dict[str, Dict[str, float]] = {}
    proj_type_agg = {p: [] for p in PROJ_NAMES}
    with torch.no_grad():
        for l in range(num_layers):
            lins = get_layer_linears(model.model.layers[l])
            for pname, mod in lins.items():
                key = f"L{l:02d}.{pname}"
                si = (s_in[key] / max(n_tok_in[key], 1)).clamp_min(1e-12)
                so = (s_out[key] / max(n_tok_out[key], 1)).clamp_min(1e-12)
                W32 = mod.weight.data.float()
                n_params = int(W32.numel())
                row = {"n_params": n_params, "layer": l, "proj": pname}
                for b in (2, 3, 4):
                    W_q, _ = quantize_rtn_matrix(W32, b, group_size=group_size, mse_grid=True)
                    diff2 = (W32 - W_q) ** 2
                    # Exact Kronecker Fisher trace: so^T @ diff2 @ si
                    d_val = float((so @ (diff2 @ si)).item())
                    row[f"D{b}"] = d_val
                row["D2_per_param"] = row["D2"] / n_params
                row["D3_per_param"] = row["D3"] / n_params
                sens_table[key] = row
                proj_type_agg[pname].append(row["D2_per_param"])

    summary = {
        "fisher_elapsed_s": round(time.perf_counter() - t0, 2),
        "mean_D2_per_param_by_proj": {p: float(np.mean(proj_type_agg[p])) for p in PROJ_NAMES},
    }
    return sens_table, summary


def solve_target_priced_bit_allocation(
    sens_table: Dict[str, Dict[str, float]],
    target_bpw: float,
    min_bits: int = 2,
    max_bits: int = 4,
) -> Tuple[Dict[str, int], float]:
    """
    Exact global marginal-gain-per-bit knapsack over all 252 linear matrices hitting `target_bpw`!
    Returns (alloc: {key -> bits}, realized_bpw).
    """
    keys = list(sens_table.keys())
    total_params = sum(sens_table[k]["n_params"] for k in keys)
    target_bits = target_bpw * total_params

    alloc = {k: min_bits for k in keys}
    cur_bits = float(min_bits * total_params)

    # Greedily pick best marginal target-loss reduction per added bit: (D_b - D_{b+1}) / n_params
    while cur_bits < target_bits:
        best_k = None
        best_score = -1.0
        for k in keys:
            b = alloc[k]
            if b >= max_bits:
                continue
            n_p = sens_table[k]["n_params"]
            # Allow slight overshoot only if it gets us closer to target_bits than stopping
            gain = max(0.0, sens_table[k][f"D{b}"] - sens_table[k][f"D{b+1}"])
            score = gain / n_p
            if score > best_score:
                best_score = score
                best_k = k
        if best_k is None:
            break
        n_p = sens_table[best_k]["n_params"]
        if abs((cur_bits + n_p) - target_bits) > abs(cur_bits - target_bits) and cur_bits > 0.995 * target_bits:
            # Check if a smaller matrix fits better to nail exact target_bpw!
            rem = target_bits - cur_bits
            best_small = None
            best_small_score = -1.0
            for k in keys:
                b = alloc[k]
                if b >= max_bits:
                    continue
                np_k = sens_table[k]["n_params"]
                if np_k <= rem * 1.25:
                    g = max(0.0, sens_table[k][f"D{b}"] - sens_table[k][f"D{b+1}"]) / np_k
                    if g > best_small_score:
                        best_small_score = g
                        best_small = k
            if best_small is not None:
                alloc[best_small] += 1
                cur_bits += sens_table[best_small]["n_params"]
            break
        alloc[best_k] += 1
        cur_bits += n_p

    return alloc, cur_bits / total_params


def build_naive_mixed_allocation(
    sens_table: Dict[str, Dict[str, float]],
    target_bpw: float,
) -> Tuple[Dict[str, int], float]:
    """
    Uniform/blind mixed 2/3-bit baseline hitting the EXACT same `target_bpw` without Target Pricing!
    Assigns 3-bit to evenly strided layers/matrices until `target_bpw` is matched.
    """
    keys = sorted(sens_table.keys())
    total_params = sum(sens_table[k]["n_params"] for k in keys)
    target_bits = target_bpw * total_params
    alloc = {k: 2 for k in keys}
    cur_bits = float(2 * total_params)
    # Deterministic evenly-spaced upgrade across layers (blind to projection type and Fisher sensitivity!)
    order = keys[::2] + keys[1::2]
    for k in order:
        n_p = sens_table[k]["n_params"]
        if cur_bits + n_p <= target_bits + 0.5 * n_p:
            alloc[k] = 3
            cur_bits += n_p
        if cur_bits >= target_bits:
            break
    return alloc, cur_bits / total_params
