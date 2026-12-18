# construction_lab.py
# Preregistered Track 1 Construction Theorem Laboratory (ADDR-CROSS-06 through PARENT-PATH-11)
# Pure NumPy + SciPy, single-threaded BLAS, untouched PCG64 seeds 71006-71011.
import os

for key in (
    "OPENBLAS_NUM_THREADS",
    "MKL_NUM_THREADS",
    "OMP_NUM_THREADS",
    "NUMEXPR_NUM_THREADS",
):
    os.environ[key] = "1"

import hashlib
import json
import platform
import sys
import time
import warnings
from datetime import datetime, timezone
from itertools import combinations, product
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import quad
from scipy.optimize import minimize
from scipy.special import expit, logsumexp
from scipy.stats import norm

EPS = 1e-12
START = time.perf_counter()
HERE = Path(__file__).resolve().parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def unit(x):
    return x / max(float(np.linalg.norm(x)), EPS)


def json_sanitize(obj):
    if isinstance(obj, dict):
        return {str(k): json_sanitize(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [json_sanitize(v) for v in obj]
    if isinstance(obj, (np.bool_, bool)):
        return bool(obj)
    if isinstance(obj, (np.integer, int)):
        return int(obj)
    if isinstance(obj, (np.floating, float)):
        v = float(obj)
        if np.isnan(v):
            return "NaN"
        if np.isposinf(v):
            return "Infinity"
        if np.isneginf(v):
            return "-Infinity"
        return v
    if isinstance(obj, np.ndarray):
        return json_sanitize(obj.tolist())
    return obj


# ----------------------------------------------------------------------
# Shared MMA & Target-Distance Primitives
# ----------------------------------------------------------------------
def attention_moments(K, V, q, bias=None):
    scores = K @ q
    if bias is not None:
        scores = scores + bias
    logZ = float(logsumexp(scores))
    p = np.exp(scores - logZ)
    kbar = p @ K
    vbar = p @ V
    Kc = K - kbar
    Vc = V - vbar
    C = (Vc.T * p) @ Kc
    return logZ, kbar, vbar, C


def moment_matched_slots(K, V, q0, slots, bias=None):
    if slots < 1:
        raise ValueError("At least one slot is required.")
    logZ, kbar, vbar, C = attention_moments(K, V, q0, bias)
    U, s, Vt = np.linalg.svd(C, full_matrices=False)
    r = min(slots - 1, len(s))
    if r == 0:
        Knew = np.repeat(kbar[None, :], slots, axis=0)
        Vnew = np.repeat(vbar[None, :], slots, axis=0)
    else:
        H = np.eye(slots) - np.ones((slots, slots)) / slots
        Q = np.linalg.qr(H[:, :r], mode="reduced")[0]
        S = np.sqrt(slots) * Q
        Bv = U[:, :r] * np.sqrt(s[:r])[None, :]
        Bk = Vt[:r].T * np.sqrt(s[:r])[None, :]
        Knew = kbar + S @ Bk.T
        Vnew = vbar + S @ Bv.T
    offsets = logZ - np.log(slots) - Knew @ q0
    return {
        "K": Knew,
        "V": Vnew,
        "bias": offsets,
        "jacobian_error_fro_sq": float(np.sum(s[r:] ** 2)),
        "singular_values": s,
    }


def eval_attention(K, V, q, bias=None):
    scores = K @ q
    if bias is not None:
        scores = scores + bias
    logZ = float(logsumexp(scores))
    p = np.exp(scores - logZ)
    return logZ, p @ V


def target_exponent(families, counts, ell):
    counts = np.asarray(counts, dtype=int)
    ell = np.asarray(ell, dtype=float)
    k = len(families)
    m = len(ell)
    size = 1 << k
    rank = np.zeros(size, dtype=int)
    mass = np.zeros(size, dtype=int)
    contains = np.zeros(size, dtype=bool)
    for mask in range(size):
        idx = [j for j in range(k) if mask & (1 << j)]
        if idx:
            A = np.vstack([families[j] for j in idx])
            r = int(np.linalg.matrix_rank(A))
        else:
            A = np.empty((0, m))
            r = 0
        rank[mask] = r
        mass[mask] = sum(int(counts[j]) for j in idx)
        contains[mask] = int(np.linalg.matrix_rank(np.vstack([A, ell]))) == r
    F = mass - rank
    best = int(F.max())
    core = 0
    for mask in np.flatnonzero(F == best):
        core |= int(mask)
    if not contains[core]:
        return 0, core
    avoid = [mask for mask in range(size) if (mask & ~core) == 0 and not contains[mask]]
    q = 1 + best - max(int(F[mask]) for mask in avoid)
    return int(q), int(core)


def target_exponent_erased(families, counts, ell, s):
    counts = np.asarray(counts, dtype=int)
    worst = np.inf
    witness = None
    for d in product(*[range(min(int(b), s) + 1) for b in counts]):
        if sum(d) > s:
            continue
        q, _ = target_exponent(families, counts - np.asarray(d), ell)
        if q < worst:
            worst = q
            witness = d
    return int(worst), tuple(int(x) for x in witness)


# ----------------------------------------------------------------------
# Experiment 6: ADDR-CROSS-06
# ----------------------------------------------------------------------
def run_addr_cross_06():
    print("\nADDR-CROSS-06: Sequence-Length Crossover & Linear-Attention Separation")
    rng = np.random.default_rng(71006)

    delta = 1.0
    beta = 4.0
    L_cross = float(1.0 + np.exp(beta * delta))
    pj_55 = float(1.0 / (1.0 + 54.0 * np.exp(-beta * delta)))
    pj_56 = float(1.0 / (1.0 + 55.0 * np.exp(-beta * delta)))
    crossover_pass = bool(pj_55 > 0.50 > pj_56)
    print(f"  L_cross={L_cross:.4f} | p_j(55)={pj_55:.6f} > 0.50 > p_j(56)={pj_56:.6f} | PASS={crossover_pass}")
    assert crossover_pass

    n_draws = 20000
    mse_rows = []
    mse_all_pass = True
    for L in [8, 32, 55, 56, 128, 512]:
        pj = float(1.0 / (1.0 + (L - 1.0) * np.exp(-beta * delta)))
        p_other = (1.0 - pj) / (L - 1.0)
        # Target value v_j ~ N(0,1), average of L-1 independent distractors ~ N(0, 1/(L-1))
        vj = rng.normal(size=n_draws)
        v_dist_mean = rng.normal(scale=1.0 / np.sqrt(L - 1.0), size=n_draws)
        A = pj * vj + (1.0 - pj) * v_dist_mean
        emp_mse = float(np.mean((A - vj) ** 2))
        theo_mse = float((L / (L - 1.0)) * (1.0 - pj) ** 2)
        rel_err = abs(emp_mse - theo_mse) / max(theo_mse, 1e-12)
        ok = bool(rel_err < 0.05 if theo_mse >= 0.01 else abs(emp_mse - theo_mse) < 5e-4)
        mse_all_pass = mse_all_pass and ok
        print(f"  L={L:3d}: p_j={pj:.5f}, emp_mse={emp_mse:.6f}, theo_mse={theo_mse:.6f}, pass={ok}")
        mse_rows.append(
            {
                "L": L,
                "p_j": pj,
                "emp_mse": emp_mse,
                "theo_mse": theo_mse,
                "rel_err": rel_err,
                "pass": ok,
            }
        )

    neg_ctrl_512_pass = bool(mse_rows[-1]["p_j"] < 0.15 and mse_rows[-1]["emp_mse"] > 0.75)

    # Random Rademacher addressing (T1.4): L=64, d=96
    L_rad, d_rad, n_trials = 64, 96, 500
    margin_ok = 0
    for _ in range(n_trials):
        K = rng.choice([-1.0, 1.0], size=(L_rad, d_rad)) / np.sqrt(d_rad)
        G = K @ K.T
        np.fill_diagonal(G, -np.inf)
        if float(np.max(G)) <= 0.5:
            margin_ok += 1
    rad_frac = margin_ok / n_trials
    rad_pass = bool(rad_frac >= 0.95)
    print(f"  Rademacher L={L_rad}, d={d_rad}: margin>=0.5 fraction={rad_frac:.4f} (bound>=0.95) PASS={rad_pass}")

    # Linear-attention rank-r separation (§4.2): L=64, r=16
    L_lin, r_lin = 64, 16
    I_L = np.eye(L_lin)
    min_err = np.inf
    for _ in range(200):
        PhiQ = rng.normal(size=(L_lin, r_lin))
        PhiK = rng.normal(size=(L_lin, r_lin))
        P = PhiQ @ PhiK.T
        # Best scalar/row rescaling or raw rank-r matrix still has rank <= r_lin
        err = float(np.sum((P - I_L) ** 2) / L_lin)
        min_err = min(min_err, err)
    # Optimal rank-r projector onto first r_lin coordinates
    P_opt = np.diag(np.r_[np.ones(r_lin), np.zeros(L_lin - r_lin)])
    opt_err = float(np.sum((P_opt - I_L) ** 2) / L_lin)
    lb = 1.0 - r_lin / L_lin
    lin_pass = bool(min_err >= lb - 1e-12 and abs(opt_err - lb) < 1e-12)
    print(f"  Linear rank-{r_lin} lower bound={lb:.4f}: random_min={min_err:.4f}, opt={opt_err:.6f} PASS={lin_pass}")
    assert lin_pass

    return {
        "L_cross": L_cross,
        "p_j_55": pj_55,
        "p_j_56": pj_56,
        "crossover_pass": crossover_pass,
        "mse_curve": mse_rows,
        "mse_all_pass": mse_all_pass,
        "neg_ctrl_512_pass": neg_ctrl_512_pass,
        "rademacher_margin_frac": rad_frac,
        "rademacher_pass": rad_pass,
        "linear_rank_lb": lb,
        "linear_random_min_err": min_err,
        "linear_opt_err": opt_err,
        "linear_pass": lin_pass,
    }


# ----------------------------------------------------------------------
# Experiment 7: MMA-SLOT-07
# ----------------------------------------------------------------------
def run_mma_slot_07():
    print("\nMMA-SLOT-07: Exact Virtual-Slot Price, Subset Barrier & Target-Restricted MMA.7")
    rng = np.random.default_rng(71007)

    m, dk, dv = 32, 12, 10
    K = rng.normal(scale=0.35, size=(m, dk))
    V = rng.normal(scale=0.5, size=(m, dv))
    q0 = rng.normal(scale=0.5, size=dk)

    orig_logZ, orig_k, orig_v, orig_C = attention_moments(K, V, q0)
    C_norm_sq = float(np.sum(orig_C**2))
    K_max = float(np.max(np.linalg.norm(K, axis=1)))
    V_max = float(np.max(np.linalg.norm(V, axis=1)))

    slot_rows = []
    all_slot_pass = True
    for b in [1, 2, 4, 8, 11]:
        comp = moment_matched_slots(K, V, q0, b)
        ret_logZ, ret_k, ret_v, ret_C = attention_moments(
            comp["K"], comp["V"], q0, comp["bias"]
        )
        logZ_err = float(abs(orig_logZ - ret_logZ))
        k_err = float(np.linalg.norm(orig_k - ret_k))
        v_err = float(np.linalg.norm(orig_v - ret_v))
        jac_err = float(np.sum((orig_C - ret_C) ** 2))
        theo_err = comp["jacobian_error_fro_sq"]
        opt_gap = float(abs(jac_err - theo_err) / max(1.0, C_norm_sq))
        ok = bool(logZ_err < 1e-10 and k_err < 1e-10 and v_err < 1e-10 and opt_gap < 1e-10)
        if b == 11:
            ok = ok and bool(jac_err < 1e-10)
        all_slot_pass = all_slot_pass and ok
        k_infl = float(np.max(np.linalg.norm(comp["K"], axis=1)) / K_max)
        v_infl = float(np.max(np.linalg.norm(comp["V"], axis=1)) / V_max)
        print(
            f"  b={b:2d}: logZ_err={logZ_err:.2e}, k_err={k_err:.2e}, v_err={v_err:.2e}, "
            f"jac_err={jac_err:.6f} (theo={theo_err:.6f}, gap={opt_gap:.2e}), "
            f"norm_infl=(K:{k_infl:.2f}x, V:{v_infl:.2f}x) PASS={ok}"
        )
        assert ok
        slot_rows.append(
            {
                "slots": b,
                "log_mass_err": logZ_err,
                "mean_key_err": k_err,
                "anchor_val_err": v_err,
                "jac_err_fro_sq": jac_err,
                "theo_jac_err_fro_sq": theo_err,
                "opt_gap_rel": opt_gap,
                "key_norm_inflation": k_infl,
                "val_norm_inflation": v_infl,
                "pass": ok,
            }
        )

    # MMA.3 Four-point scalar subset barrier
    k4 = np.array([[-2.0], [-1.0], [1.0], [2.0]])
    v4 = k4.copy()
    q4 = np.array([0.0])
    _, _, _, C4 = attention_moments(k4, v4, q4)
    J_true = float(C4[0, 0])  # 2.5
    # Exhaustive check of all 2-token subsets with zero mean: must pick (-a, +b) with p_1*a = p_2*b => J = a*b
    subset_vals = []
    for i, j in combinations(range(4), 2):
        ki, kj = float(k4[i, 0]), float(k4[j, 0])
        if ki * kj < 0:  # can achieve zero mean
            a_val, b_val = abs(ki), abs(kj)
            # p_i = b/(a+b), p_j = a/(a+b) -> mean=0, var = p_i a^2 + p_j b^2 = a*b
            subset_vals.append(a_val * b_val)
    best_subset_err = float(min(abs(v - J_true) for v in subset_vals))
    mma4 = moment_matched_slots(k4, v4, q4, slots=2)
    _, _, _, C4_mma = attention_moments(mma4["K"], mma4["V"], q4, mma4["bias"])
    mma4_err = float(abs(float(C4_mma[0, 0]) - J_true))
    subset_pass = bool(abs(best_subset_err - 0.5) < 1e-12 and mma4_err < 1e-12)
    print(f"  MMA.3 4-point: J_true={J_true}, zero-mean 2-subsets={subset_vals}, best_subset_err={best_subset_err}, MMA2_err={mma4_err:.2e} PASS={subset_pass}")
    assert subset_pass

    # MMA.7 Target-restricted slot price: rq=2, rp=2 => 3 virtual slots suffice for exact restricted Jacobian!
    U_sub = np.linalg.qr(rng.normal(size=(dk, 2)))[0]
    P_sub = np.linalg.qr(rng.normal(size=(dv, 2)))[0]
    C_rel = P_sub.T @ orig_C @ U_sub  # (2, 2)
    C_prime = P_sub @ C_rel @ U_sub.T  # rank 2 inside (dv, dk)
    U_cp, s_cp, Vt_cp = np.linalg.svd(C_prime, full_matrices=False)
    r_sub = 2
    b_sub = 3
    H3 = np.eye(b_sub) - np.ones((b_sub, b_sub)) / b_sub
    Q3 = np.linalg.qr(H3[:, :r_sub], mode="reduced")[0]
    S3 = np.sqrt(b_sub) * Q3
    Bv3 = U_cp[:, :r_sub] * np.sqrt(s_cp[:r_sub])[None, :]
    Bk3 = Vt_cp[:r_sub].T * np.sqrt(s_cp[:r_sub])[None, :]
    K_sub = orig_k + S3 @ Bk3.T
    V_sub = orig_v + S3 @ Bv3.T
    off_sub = orig_logZ - np.log(b_sub) - K_sub @ q0
    rlogZ, rk, rv, rC = attention_moments(K_sub, V_sub, q0, off_sub)
    restricted_err = float(np.linalg.norm(P_sub.T @ (orig_C - rC) @ U_sub, ord="fro"))
    mma7_pass = bool(
        restricted_err < 1e-10
        and abs(orig_logZ - rlogZ) < 1e-10
        and np.linalg.norm(orig_k - rk) < 1e-10
        and np.linalg.norm(orig_v - rv) < 1e-10
    )
    print(f"  MMA.7 target-restricted (b=3 vs full b=11): restricted_jac_err={restricted_err:.2e} PASS={mma7_pass}")
    assert mma7_pass

    # MMA.5 Multi-block greedy optimal allocation (G=8 blocks, total budget B=24 vs uniform b_g=3)
    G_blocks = 8
    B_tot = 24
    max_s = 6
    weights_g = rng.uniform(0.5, 2.0, size=G_blocks)
    # Heterogeneous spectra: first 3 blocks high-rank, last 5 low-rank
    spectra = []
    for g in range(G_blocks):
        if g < 3:
            sv = np.array([3.0, 2.2, 1.6, 1.1, 0.7, 0.2]) * (1.0 + 0.1 * g)
        else:
            sv = np.array([0.8, 0.15, 0.05, 0.02, 0.01, 0.005])
        spectra.append(sv)

    def block_loss(alloc):
        tot = 0.0
        for g, bg in enumerate(alloc):
            tot += float(weights_g[g] * np.sum(spectra[g][bg - 1 :] ** 2))
        return tot

    # Greedy MMA.5
    gains = []
    for g in range(G_blocks):
        for idx, sv in enumerate(spectra[g]):
            gains.append((float(weights_g[g] * sv * sv), g, idx))
    gains.sort(key=lambda x: x[0], reverse=True)
    alloc_greedy = [1] * G_blocks
    for _val, g, _idx in gains[: B_tot - G_blocks]:
        alloc_greedy[g] += 1
    loss_greedy = block_loss(alloc_greedy)
    loss_uniform = block_loss([3] * G_blocks)

    # Exact DP check for global optimality over all b_g >= 1, sum b_g = B_tot
    dp = {0: 0.0}
    for g in range(G_blocks):
        ndp = {}
        for used, cost in dp.items():
            for bg in range(1, max_s + 2):
                nu = used + bg
                if nu > B_tot - (G_blocks - 1 - g):
                    continue
                nc = cost + float(weights_g[g] * np.sum(spectra[g][bg - 1 :] ** 2))
                if nu not in ndp or nc < ndp[nu]:
                    ndp[nu] = nc
        dp = ndp
    loss_dp_opt = dp[B_tot]
    mma5_pass = bool(abs(loss_greedy - loss_dp_opt) < 1e-12 and loss_greedy < loss_uniform)
    print(f"  MMA.5 allocation: greedy={alloc_greedy} loss={loss_greedy:.6f} (DP_opt={loss_dp_opt:.6f}) vs uniform={loss_uniform:.6f} PASS={mma5_pass}")
    assert mma5_pass

    return {
        "slot_sweep": slot_rows,
        "all_slot_pass": all_slot_pass,
        "mma3_subset_barrier": {
            "J_true": J_true,
            "zero_mean_2subsets": subset_vals,
            "best_subset_err": best_subset_err,
            "mma2_err": mma4_err,
            "pass": subset_pass,
        },
        "mma7_target_restricted": {
            "slots_used": b_sub,
            "full_slots_needed": 11,
            "restricted_jac_err": restricted_err,
            "pass": mma7_pass,
        },
        "mma5_allocation": {
            "alloc_greedy": alloc_greedy,
            "loss_greedy": loss_greedy,
            "loss_dp_opt": loss_dp_opt,
            "loss_uniform": loss_uniform,
            "pass": mma5_pass,
        },
    }


# ----------------------------------------------------------------------
# Experiment 8: MMA-DRIFT-08
# ----------------------------------------------------------------------
def run_mma_drift_08():
    print("\nMMA-DRIFT-08: Local Taylor Rates O(delta) vs O(delta^2) & Far-Anchor MMA.6 Control")
    rng = np.random.default_rng(71008)

    m, dk, dv = 24, 6, 5
    K = rng.normal(scale=0.4, size=(m, dk))
    V = rng.normal(scale=0.6, size=(m, dv))
    q0 = rng.normal(scale=0.4, size=dk)

    centroid = moment_matched_slots(K, V, q0, slots=1)
    mma_full = moment_matched_slots(K, V, q0, slots=dv + 1)  # rank(C) <= 5 => 6 slots exact!

    d_dir = unit(rng.normal(size=dk))
    eps_grid = np.array([1e-4, 3e-4, 1e-3, 3e-3, 1e-2])
    err_cent_F, err_mma_F, err_cent_Z, err_mma_Z = [], [], [], []
    for eps in eps_grid:
        q = q0 + eps * d_dir
        z_t, f_t = eval_attention(K, V, q)
        z_c, f_c = eval_attention(centroid["K"], centroid["V"], q, centroid["bias"])
        z_m, f_m = eval_attention(mma_full["K"], mma_full["V"], q, mma_full["bias"])
        err_cent_F.append(float(np.linalg.norm(f_t - f_c)))
        err_mma_F.append(float(np.linalg.norm(f_t - f_m)))
        err_cent_Z.append(float(abs(z_t - z_c)))
        err_mma_Z.append(float(abs(z_t - z_m)))

    slope_cent_F = float(np.polyfit(np.log(eps_grid), np.log(err_cent_F), 1)[0])
    slope_mma_F = float(np.polyfit(np.log(eps_grid), np.log(err_mma_F), 1)[0])
    slope_cent_Z = float(np.polyfit(np.log(eps_grid), np.log(err_cent_Z), 1)[0])
    slope_mma_Z = float(np.polyfit(np.log(eps_grid), np.log(err_mma_Z), 1)[0])

    slopes_pass = bool(
        0.95 <= slope_cent_F <= 1.05
        and 1.95 <= slope_mma_F <= 2.05
        and 1.95 <= slope_cent_Z <= 2.05
        and 1.95 <= slope_mma_Z <= 2.05
    )
    print(
        f"  Slopes: cent_F={slope_cent_F:.4f} (~1), mma_F={slope_mma_F:.4f} (~2), "
        f"cent_Z={slope_cent_Z:.4f} (~2), mma_Z={slope_mma_Z:.4f} (~2) PASS={slopes_pass}"
    )

    # Far-anchor MMA.6 negative control: hidden needle key orthogonal to q0 with tiny anchor weight
    dk2, dv2 = 8, 8
    q_anc = np.zeros(dk2); q_anc[0] = 10.0
    K_far = np.zeros((16, dk2))
    K_far[:15, 0] = 1.0 + 0.05 * rng.normal(size=15)
    K_far[:15, 2:] = 0.1 * rng.normal(size=(15, dk2 - 2))
    # Needle token at index 15: zero component on q_anc (weight ~ exp(-10) = 4.5e-5), strong on coord 1
    K_far[15, 1] = 2.0
    V_far = np.zeros((16, dv2))
    V_far[:15, 0] = 1.0
    V_far[15, 1] = 10.0  # distinct needle value!
    mma_far = moment_matched_slots(K_far, V_far, q_anc, slots=4)
    q_far = np.zeros(dk2); q_far[1] = 8.0
    _, f_true_far = eval_attention(K_far, V_far, q_far)
    _, f_mma_far = eval_attention(mma_far["K"], mma_far["V"], q_far, mma_far["bias"])
    far_rel_err = float(np.linalg.norm(f_true_far - f_mma_far) / np.linalg.norm(f_true_far))
    far_neg_ctrl_pass = bool(far_rel_err > 0.50)
    print(f"  Far-anchor MMA.6 negative control: rel_err={far_rel_err:.4f} (>0.50 expected) PASS={far_neg_ctrl_pass}")

    return {
        "eps_grid": eps_grid.tolist(),
        "err_cent_F": err_cent_F,
        "err_mma_F": err_mma_F,
        "err_cent_Z": err_cent_Z,
        "err_mma_Z": err_mma_Z,
        "slope_cent_F": slope_cent_F,
        "slope_mma_F": slope_mma_F,
        "slope_cent_Z": slope_cent_Z,
        "slope_mma_Z": slope_mma_Z,
        "slopes_pass": slopes_pass,
        "far_anchor_rel_err": far_rel_err,
        "far_neg_ctrl_pass": far_neg_ctrl_pass,
    }


# ----------------------------------------------------------------------
# Experiment 9: NULL-ATTN-09
# ----------------------------------------------------------------------
def nuisance_safe_geometry(F, Sigma, c):
    inv_F = np.linalg.solve(Sigma, F)
    gram = F.T @ inv_F
    w0 = inv_F @ (np.linalg.pinv(gram) @ c)
    assert np.allclose(F.T @ w0, c, rtol=1e-9, atol=1e-10)
    R = np.eye(len(F)) - F @ np.linalg.pinv(F)
    return w0, R


def run_null_attn_09():
    print("\nNULL-ATTN-09: Signed Attention, Equivariant Corrector & Exact Gaussian Control")
    rng = np.random.default_rng(71009)

    # Part A: N.1-N.2 Signed attention offset invariance
    s_role = np.array([1, 1, 1, 1, -1, -1, -1, -1], dtype=float)
    logits = rng.normal(size=8)
    p_pos = np.where(s_role > 0, np.exp(logits), 0.0); p_pos /= p_pos.sum()
    p_neg = np.where(s_role < 0, np.exp(logits), 0.0); p_neg /= p_neg.sum()
    max_signed_err = 0.0
    for b_off in [-1000.0, 0.0, 1000.0]:
        for x_true in [-1.0, 1.0]:
            y = b_off + s_role * x_true
            f_sig = 0.5 * float(p_pos @ y - p_neg @ y)
            max_signed_err = max(max_signed_err, abs(f_sig - x_true))
    signed_pass = bool(max_signed_err < 1e-12)
    print(f"  N.2 signed attention max err across b in [-1000,1000]: {max_signed_err:.2e} PASS={signed_pass}")
    assert signed_pass

    # Part B: N.3-N.5 Complete equivariant corrector on Gaussian (negative) vs Heavy-tail outlier (positive)
    n_sens, p_lat = 12, 4
    F = rng.normal(size=(n_sens, p_lat))
    F[:, 2] = 1.0  # explicit common-mode nuisance offset column
    Sigma = np.eye(n_sens)
    c = np.array([1.0, 0.0, 0.0, 0.0])
    w0, R = nuisance_safe_geometry(F, Sigma, c)

    def fit_mlp(X_in, base_in, target_in, width=24, ridge=1e-5, seed_rng=None):
        n, d = X_in.shape
        h = width
        p0 = np.concatenate(
            [
                seed_rng.normal(size=d * h) / np.sqrt(d),
                np.zeros(h),
                0.05 * seed_rng.normal(size=h),
            ]
        )

        def unpack(p):
            W = p[: d * h].reshape(d, h)
            b = p[d * h : d * h + h]
            a = p[d * h + h :]
            return W, b, a

        def fg(p):
            W, b, a = unpack(p)
            Z = X_in @ W + b
            S = expit(Z)
            H = Z * S
            res = base_in + H @ a - target_in
            loss = 0.5 * float(np.mean(res**2)) + 0.5 * ridge * float(p @ p)
            g = res / n
            dZ = g[:, None] * a[None, :] * (S + Z * S * (1 - S))
            grad = np.concatenate([(X_in.T @ dZ).ravel(), dZ.sum(axis=0), H.T @ g]) + ridge * p
            return loss, grad

        # Analytic gradcheck
        v_dir = unit(seed_rng.normal(size=len(p0)))
        h_fd = 1e-6
        _, g0 = fg(p0)
        lp, _ = fg(p0 + h_fd * v_dir)
        lm, _ = fg(p0 - h_fd * v_dir)
        num = (lp - lm) / (2 * h_fd)
        ana = float(v_dir @ g0)
        gerr = float(abs(num - ana) / max(1.0, abs(num), abs(ana)))

        fit = minimize(fg, p0, jac=True, method="L-BFGS-B", options={"maxiter": 150, "ftol": 1e-11})
        W, b, a = unpack(fit.x)

        def pred_fn(X_new, base_new):
            Z = X_new @ W + b
            return base_new + (Z * expit(Z)) @ a

        return pred_fn, gerr, int(fit.nit)

    def draw_dataset(n_obs, heavy_tail=False, shift_scale=1.0):
        x = rng.normal(scale=shift_scale, size=(n_obs, p_lat))
        eps = rng.normal(scale=0.5, size=(n_obs, n_sens))
        if heavy_tail:
            # 35% of observations suffer a single random sensor spike N(0, 6^2)
            has_spike = rng.random(n_obs) < 0.35
            idx_s = rng.integers(0, n_sens, size=n_obs)
            spikes = rng.normal(scale=6.0, size=n_obs) * has_spike
            eps[np.arange(n_obs), idx_s] += spikes
        Y = x @ F.T + eps
        target = x @ c
        return Y, target

    out_regimes = {}
    for regime, is_heavy in [("gaussian_neg_ctrl", False), ("heavy_tail_pos", True)]:
        Y_tr, t_tr = draw_dataset(4096, heavy_tail=is_heavy, shift_scale=1.0)
        Y_te, t_te = draw_dataset(8192, heavy_tail=is_heavy, shift_scale=1.0)
        Y_sh, t_sh = draw_dataset(8192, heavy_tail=is_heavy, shift_scale=100.0)

        pred_safe, gerr_safe, nit_safe = fit_mlp(Y_tr @ R.T, Y_tr @ w0, t_tr, width=24, ridge=1e-5, seed_rng=rng)
        assert gerr_safe < 1e-6

        # Exact affine equivariance audit at ||a|| = 1e4
        a_big = 1e4 * unit(rng.normal(size=p_lat))
        f_orig = pred_safe(Y_te[:256] @ R.T, Y_te[:256] @ w0)
        Y_moved = Y_te[:256] + (F @ a_big)[None, :]
        f_moved = pred_safe(Y_moved @ R.T, Y_moved @ w0)
        eq_err = float(np.max(np.abs((f_moved - f_orig) - float(c @ a_big))))
        assert eq_err < 1e-9

        mse_blue_te = float(np.mean((Y_te @ w0 - t_te) ** 2))
        mse_safe_te = float(np.mean((pred_safe(Y_te @ R.T, Y_te @ w0) - t_te) ** 2))
        mse_blue_sh = float(np.mean((Y_sh @ w0 - t_sh) ** 2))
        mse_safe_sh = float(np.mean((pred_safe(Y_sh @ R.T, Y_sh @ w0) - t_sh) ** 2))

        mse_raw_sh = None
        if is_heavy:
            pred_raw, _, _ = fit_mlp(Y_tr, np.zeros(len(t_tr)), t_tr, width=24, ridge=1e-5, seed_rng=rng)
            mse_raw_sh = float(np.mean((pred_raw(Y_sh, np.zeros(len(t_sh))) - t_sh) ** 2))

        print(
            f"  {regime}: gradcheck={gerr_safe:.2e}, eq_err(1e4)={eq_err:.2e}, "
            f"BLUE_te={mse_blue_te:.4f}, SAFE_te={mse_safe_te:.4f} (ratio={mse_safe_te/mse_blue_te:.4f}), "
            f"SAFE_shift={mse_safe_sh:.4f}" + (f", RAW_MLP_shift={mse_raw_sh:.2f}" if mse_raw_sh is not None else "")
        )
        out_regimes[regime] = {
            "gradcheck": gerr_safe,
            "nit": nit_safe,
            "equivariance_err_1e4": eq_err,
            "mse_blue_te": mse_blue_te,
            "mse_safe_te": mse_safe_te,
            "ratio_safe_over_blue_te": float(mse_safe_te / mse_blue_te),
            "mse_blue_shift": mse_blue_sh,
            "mse_safe_shift": mse_safe_sh,
            "mse_raw_mlp_shift": mse_raw_sh,
        }

    gauss_pass = bool(out_regimes["gaussian_neg_ctrl"]["ratio_safe_over_blue_te"] >= 0.98)
    heavy_pass = bool(
        out_regimes["heavy_tail_pos"]["ratio_safe_over_blue_te"] <= 0.80
        and out_regimes["heavy_tail_pos"]["mse_safe_shift"] <= 0.80 * out_regimes["heavy_tail_pos"]["mse_blue_shift"]
        and out_regimes["heavy_tail_pos"]["mse_raw_mlp_shift"] > 100.0
    )
    print(f"  Gaussian neg-ctrl PASS={gauss_pass} | Heavy-tail pos PASS={heavy_pass}")

    return {
        "signed_attention_max_err": max_signed_err,
        "signed_pass": signed_pass,
        "regimes": out_regimes,
        "gaussian_neg_ctrl_pass": gauss_pass,
        "heavy_tail_pos_pass": heavy_pass,
    }


# ----------------------------------------------------------------------
# Experiment 10: CUT-SYNTH-10
# ----------------------------------------------------------------------
def run_cut_synth_10():
    print("\nCUT-SYNTH-10: Target Erasure Distance P.1-P.4 & EEG.1 Montage Recovery")
    rng = np.random.default_rng(71010)

    e2, e3, e5 = np.eye(2), np.eye(3), np.eye(5)
    catalog = [
        ("plane-only", [e2, e2[[1]]], [2, 0], e2[0]),
        ("orthogonal-helper-1", [e2, e2[[1]]], [2, 1], e2[0]),
        ("orthogonal-helper-10", [e2, e2[[1]]], [2, 10], e2[0]),
        ("target-line-counterexample", [e2, e2[[0]]], [2, 2], e2[0]),
        ("reducible-global-critical", [e5[[0]], e5[1:]], [4, 1], e5[0]),
        (
            "parallel-path",
            [(e3[0] + e3[1])[None, :], e3[[1]], (e3[0] + e3[2])[None, :], e3[[2]]],
            [1, 1, 1, 1],
            e3[0],
        ),
    ]

    def can_recover(A, ell):
        if len(A) == 0:
            return False
        # ell in row-space(A) iff rank([A; ell]) == rank(A)
        r = int(np.linalg.matrix_rank(A))
        return int(np.linalg.matrix_rank(np.vstack([A, ell]))) == r

    def empirical_erasure_distance(W_list, counts, ell):
        # Realize generic Gaussian rows in each W_j
        rows = []
        for Wj, bj in zip(W_list, counts):
            if bj > 0:
                G = rng.normal(size=(bj, Wj.shape[0]))
                rows.append(G @ Wj)
        A = np.vstack(rows)
        n_rows = len(A)
        if not can_recover(A, ell):
            return 0
        for s in range(1, n_rows + 1):
            for D in combinations(range(n_rows), s):
                mask = np.ones(n_rows, dtype=bool)
                mask[list(D)] = False
                if not can_recover(A[mask], ell):
                    return s
        return n_rows

    p1_rows = []
    p1_all_pass = True
    for name, W, b, ell in catalog:
        q_star, _ = target_exponent(W, b, ell)
        d_ell = empirical_erasure_distance(W, b, ell)
        erased_ok = True
        for s in [0, 1, 2]:
            qs, _ = target_exponent_erased(W, b, ell, s)
            if qs != max(q_star - s, 0):
                erased_ok = False
        ok = bool(d_ell == q_star and erased_ok)
        p1_all_pass = p1_all_pass and ok
        print(f"  P.1/P.2 {name:26s}: q*={q_star}, d_ell={d_ell}, q_s==max(q*-s,0)={erased_ok} PASS={ok}")
        assert ok
        p1_rows.append({"name": name, "q_star": q_star, "d_ell": d_ell, "erased_identity": erased_ok, "pass": ok})

    # P.4 Equal-channel-count separation: 2 parallel paths (lengths 2 and 4), 12 scalar channels
    # Verify electrical conductance identity against exact lstsq first!
    edges = [(0, 1), (1, 2), (0, 3), (3, 4), (4, 5), (5, 2)]
    ell_graph = np.array([1.0, 0.0, -1.0, 0.0, 0.0, 0.0])  # x_0 - x_2

    def check_electrical_identity(alloc):
        rows = []
        G_edge = []
        for (u, v), bk in zip(edges, alloc):
            if bk == 0:
                G_edge.append(0.0)
                continue
            gains = rng.normal(size=bk)
            G_edge.append(float(np.sum(gains**2)))
            for g in gains:
                row = np.zeros(6)
                row[u] = g
                row[v] = -g
                rows.append(row)
        A = np.vstack(rows)
        u_sol = np.linalg.lstsq(A.T, ell_graph, rcond=None)[0]
        k2_lstsq = float(u_sol @ u_sol)
        # Conductance formula
        g1 = 0.0 if (G_edge[0] == 0 or G_edge[1] == 0) else 1.0 / (1.0 / G_edge[0] + 1.0 / G_edge[1])
        g2 = 0.0 if any(g == 0 for g in G_edge[2:]) else 1.0 / sum(1.0 / g for g in G_edge[2:])
        k2_elec = 1.0 / (g1 + g2)
        return float(abs(k2_lstsq - k2_elec) / max(1.0, k2_lstsq))

    elec_err = max(check_electrical_identity([2, 2, 2, 2, 2, 2]), check_electrical_identity([4, 4, 1, 1, 1, 1]))
    assert elec_err < 1e-10
    print(f"  Electrical vs lstsq verification error: {elec_err:.2e}")

    # Monte Carlo n=20000 of worst-case post-2-deletion kappa_2^2
    n_mc = 20000

    def sample_graph_k2(alloc):
        Gs = [rng.chisquare(bk, size=n_mc) if bk > 0 else np.zeros(n_mc) for bk in alloc]
        g1 = np.zeros(n_mc) if (alloc[0] == 0 or alloc[1] == 0) else 1.0 / (1.0 / Gs[0] + 1.0 / Gs[1])
        g2 = np.zeros(n_mc) if any(bk == 0 for bk in alloc[2:]) else 1.0 / sum(1.0 / g for g in Gs[2:])
        return 1.0 / (g1 + g2)

    # Worst 2-deletion on uniform (2,2; 2,2,2,2) -> (0,2; 2,2,2,2) [q=2]
    k2_unif_del2 = sample_graph_k2([0, 2, 2, 2, 2, 2])
    # Two worst 2-deletions on priced (4,4; 1,1,1,1): (3,4; 0,1,1,1) and (2,4; 1,1,1,1), both q=3
    k2_priced_a = sample_graph_k2([3, 4, 0, 1, 1, 1])
    k2_priced_b = sample_graph_k2([2, 4, 1, 1, 1, 1])

    q95_u, q99_u = [float(x) for x in np.quantile(k2_unif_del2, [0.95, 0.99])]
    q95_pa, q99_pa = [float(x) for x in np.quantile(k2_priced_a, [0.95, 0.99])]
    q95_pb, q99_pb = [float(x) for x in np.quantile(k2_priced_b, [0.95, 0.99])]
    q95_p = max(q95_pa, q95_pb)
    q99_p = max(q99_pa, q99_pb)

    p4_pass = bool(q99_u > 20.0 and q99_p < 0.35 * q99_u and q95_p < 0.50 * q95_u)
    print(
        f"  P.4 worst post-2-del: uniform(q=2) q95={q95_u:.2f}, q99={q99_u:.2f}, mean={np.mean(k2_unif_del2):.2f} | "
        f"priced(q=3) worst q95={q95_p:.2f}, q99={q99_p:.2f} (a_mean={np.mean(k2_priced_a):.3f} vs theo 1.500, b_mean={np.mean(k2_priced_b):.3f}) PASS={p4_pass}"
    )

    # EEG.1: 16-edge two-neighborhood K5 \ {2 disjoint edges} montage exhaustive 1- and 2-edge deletion audit
    # Vertices 0..4 (C3 neighborhood: 0=C3, 1..4=FC3,C1,C5,CP3) and 5..9 (C4 neighborhood: 5=C4, 6..9=FC4,C2,C6,CP4)
    def k5_minus_2(offset):
        all_e = list(combinations(range(offset, offset + 5), 2))
        # Drop two disjoint edges: (offset+1, offset+2) and (offset+3, offset+4)
        drop = {(offset + 1, offset + 2), (offset + 3, offset + 4)}
        return [e for e in all_e if e not in drop]

    eeg_edges = k5_minus_2(0) + k5_minus_2(5)
    assert len(eeg_edges) == 16
    B_inc = np.zeros((16, 10))
    for idx, (u, v) in enumerate(eeg_edges):
        B_inc[idx, u] = 1.0
        B_inc[idx, v] = -1.0

    ell_L = np.array([1.0, -0.25, -0.25, -0.25, -0.25, 0, 0, 0, 0, 0])
    ell_R = np.array([0, 0, 0, 0, 0, 1.0, -0.25, -0.25, -0.25, -0.25])
    x_test = rng.normal(size=(256, 10)) + rng.normal(scale=100.0, size=(256, 1))  # huge common reference offset!
    y_edges = x_test @ B_inc.T
    tL_true = x_test @ ell_L
    tR_true = x_test @ ell_R

    eeg_max_err = {1: 0.0, 2: 0.0}
    eeg_counts = {1: 0, 2: 0}
    for s in [1, 2]:
        for D in combinations(range(16), s):
            keep = [i for i in range(16) if i not in D]
            B_sub = B_inc[keep]
            wL = np.linalg.lstsq(B_sub.T, ell_L, rcond=None)[0]
            wR = np.linalg.lstsq(B_sub.T, ell_R, rcond=None)[0]
            errL = float(np.max(np.abs(y_edges[:, keep] @ wL - tL_true)))
            errR = float(np.max(np.abs(y_edges[:, keep] @ wR - tR_true)))
            eeg_max_err[s] = max(eeg_max_err[s], errL, errR)
            eeg_counts[s] += 1

    eeg_pass = bool(eeg_counts[1] == 16 and eeg_counts[2] == 120 and max(eeg_max_err.values()) < 1e-12)
    print(f"  EEG.1 16-edge montage: 1-del ({eeg_counts[1]}/16 max_err={eeg_max_err[1]:.2e}), 2-del ({eeg_counts[2]}/120 max_err={eeg_max_err[2]:.2e}) PASS={eeg_pass}")
    assert eeg_pass

    return {
        "p1_p2_catalog": p1_rows,
        "p1_all_pass": p1_all_pass,
        "electrical_identity_err": elec_err,
        "p4_equal_channel": {
            "uniform_q95": q95_u,
            "uniform_q99": q99_u,
            "uniform_sample_mean": float(np.mean(k2_unif_del2)),
            "priced_a_q95": q95_pa,
            "priced_a_q99": q99_pa,
            "priced_a_mean": float(np.mean(k2_priced_a)),
            "priced_b_q95": q95_pb,
            "priced_b_q99": q99_pb,
            "priced_b_mean": float(np.mean(k2_priced_b)),
            "pass": p4_pass,
        },
        "eeg1_montage": {
            "del1_count": eeg_counts[1],
            "del2_count": eeg_counts[2],
            "del1_max_err": eeg_max_err[1],
            "del2_max_err": eeg_max_err[2],
            "pass": eeg_pass,
        },
    }


# ----------------------------------------------------------------------
# Experiment 11: PARENT-PATH-11
# ----------------------------------------------------------------------
def run_parent_path_11():
    print("\nPARENT-PATH-11: Residual Parent Fidelity T1.6 & Curvature Lower Bound")
    rng = np.random.default_rng(71011)

    def silu(z):
        return z * expit(z)

    c2 = float(quad(lambda z: (z * z - 1) * silu(z) * norm.pdf(z), -12, 12, epsabs=1e-12, epsrel=1e-12)[0])
    c31 = float(quad(lambda z: (z**3 - 3 * z) * z * silu(z) * norm.pdf(z), -12, 12, epsabs=1e-12, epsrel=1e-12)[0])
    D_sig = c31 - 3 * c2

    def fd_curvature(alpha_val):
        def corr(t):
            z = np.sin(t)
            h = alpha_val * z
            return 3 * c2 * alpha_val * z * z + D_sig * h * z**3

        hfd = 1e-4
        return float(-(corr(hfd) - 2 * corr(0.0) + corr(-hfd)) / hfd**2)

    d = 32
    wstar = np.zeros(d); wstar[0] = 1.0
    alpha = 0.7
    u = np.zeros(d); u[0] = alpha; u[1] = np.sqrt(1 - alpha**2)

    rows = []
    all_pass = True
    for delta in [0.0, 0.1, 0.2, 0.3, 0.5]:
        bound_align = (alpha - delta) / (1.0 + delta)
        bound_curv = 6.0 * c2 * bound_align

        # Random perturbations inside ball ||du|| <= delta + adversarial directions
        dirs = rng.normal(size=(10000, d))
        dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        radii = delta * (rng.random(10000) ** (1.0 / d))
        du = dirs * radii[:, None]
        # Add explicit adversarial directions: -delta*wstar and exact tangent-sphere minimizer
        adv = np.vstack(
            [
                -delta * wstar[None, :],
                delta * (u[None, :] - wstar[None, :] / max(alpha, EPS))
                / max(np.linalg.norm(u - wstar / max(alpha, EPS)), EPS),
            ]
        )
        du_all = np.vstack([du, adv])
        u_new = u[None, :] + du_all
        u_new /= np.linalg.norm(u_new, axis=1, keepdims=True)
        aligns = u_new @ wstar
        min_align = float(np.min(aligns))
        curv_at_min = fd_curvature(min_align)  # negative curvature!
        ok = bool(min_align >= bound_align - 1e-12 and (-curv_at_min) >= bound_curv - 1e-6)
        all_pass = all_pass and ok
        print(
            f"  delta={delta:.1f}: min_align={min_align:.6f} >= bound={bound_align:.6f} | "
            f"|J''(0)|={-curv_at_min:.6f} >= bound={bound_curv:.6f} PASS={ok}"
        )
        assert ok
        rows.append(
            {
                "delta": delta,
                "min_observed_align": min_align,
                "bound_align": bound_align,
                "curv_at_min_align": curv_at_min,
                "bound_abs_curv": bound_curv,
                "pass": ok,
            }
        )

    curv_zero = fd_curvature(0.0)
    curv_neg = fd_curvature(-0.7)
    neg_ctrl_pass = bool(abs(curv_zero) < 1e-8 and curv_neg > 1.47)
    print(f"  Negative controls: alpha=0 -> J''={curv_zero:.2e}, alpha=-0.7 -> J''={curv_neg:+.6f} PASS={neg_ctrl_pass}")
    assert neg_ctrl_pass

    return {
        "c2": c2,
        "D_sigma": D_sig,
        "perturbation_sweep": rows,
        "all_perturbation_pass": all_pass,
        "neg_ctrl_alpha0_curv": curv_zero,
        "neg_ctrl_alpha_neg07_curv": curv_neg,
        "neg_ctrl_pass": neg_ctrl_pass,
    }


def timed(name, fn):
    t0 = time.perf_counter()
    res = fn()
    dt = float(time.perf_counter() - t0)
    print(f"TIMING {name}: {dt:.3f}s")
    return res, dt


if __name__ == "__main__":
    results = {
        "metadata": {
            "timestamp_utc": datetime.now(timezone.utc).isoformat(),
            "python": sys.version,
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "platform": platform.platform(),
            "source_hashes_sha256": {
                "PREREGISTRATION_TRACK1.md": sha256_file(HERE / "PREREGISTRATION_TRACK1.md"),
                "construction_lab.py": sha256_file(HERE / "construction_lab.py"),
            },
        },
        "timings_seconds": {},
        "warnings": [],
        "experiments": {},
    }

    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        r6, t6 = timed("ADDR-CROSS-06", run_addr_cross_06)
        r7, t7 = timed("MMA-SLOT-07", run_mma_slot_07)
        r8, t8 = timed("MMA-DRIFT-08", run_mma_drift_08)
        r9, t9 = timed("NULL-ATTN-09", run_null_attn_09)
        r10, t10 = timed("CUT-SYNTH-10", run_cut_synth_10)
        r11, t11 = timed("PARENT-PATH-11", run_parent_path_11)
        results["warnings"] = [
            {"category": w.category.__name__, "message": str(w.message), "lineno": int(w.lineno)}
            for w in caught
        ]

    elapsed = float(time.perf_counter() - START)
    results["timings_seconds"] = {
        "ADDR-CROSS-06": t6,
        "MMA-SLOT-07": t7,
        "MMA-DRIFT-08": t8,
        "NULL-ATTN-09": t9,
        "CUT-SYNTH-10": t10,
        "PARENT-PATH-11": t11,
        "total_elapsed_seconds": elapsed,
        "runtime_target_under_20s": bool(elapsed < 20.0),
    }
    results["experiments"] = {
        "ADDR-CROSS-06": r6,
        "MMA-SLOT-07": r7,
        "MMA-DRIFT-08": r8,
        "NULL-ATTN-09": r9,
        "CUT-SYNTH-10": r10,
        "PARENT-PATH-11": r11,
    }
    out_path = HERE / "results_track1.json"
    out_path.write_text(json.dumps(json_sanitize(results), indent=2, allow_nan=False) + "\n", encoding="utf-8")
    print(f"\nTOTAL ELAPSED: {elapsed:.3f}s | WARNINGS: {len(results['warnings'])} | WRITTEN: {out_path}")
