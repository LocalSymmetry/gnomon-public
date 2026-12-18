import os

# Enforce single-threaded BLAS before importing NumPy (per PREREGISTRATION.md)
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import hashlib
import itertools as it
import json
import math
import platform
import sys
import time
from pathlib import Path

import numpy as np
import scipy
from scipy import optimize, stats

BASE = Path(__file__).resolve().parent
EVEN30_PATH = Path(__file__).resolve().parent.parent / "legal-probes" / "even30.json"
EXPECTED_EVEN30_SHA256 = "4B05E999286443AB16BBD8DFCBAFBC04612BE68C7A74E0D7F11C4873DBABEC5C"


def make_rng(seed: int) -> np.random.Generator:
    return np.random.Generator(np.random.PCG64(seed))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest().upper()


# ======================================================================
# Shared Core Primitives (from Rounds 1 & 2)
# ======================================================================
def fiber_audit(M, target):
    M = np.asarray(M)
    T = np.asarray(target)
    if M.ndim == 1:
        M = M[:, None]
    if T.ndim == 1:
        T = T[:, None]
    seen = {}
    for i, row in enumerate(M):
        key = tuple(row.tolist())
        if key in seen:
            j = seen[key]
            if not np.array_equal(T[i], T[j]):
                return {"status": "COLLISION", "witness": [int(j), int(i)]}
        else:
            seen[key] = i
    return {"status": "RECOVERABLE", "n_fibers": len(seen)}


def numerical_rank(X, rtol=1e-11):
    X = np.asarray(X, float)
    if X.size == 0:
        return 0
    s = np.linalg.svd(X, compute_uv=False)
    if len(s) == 0 or s[0] == 0:
        return 0
    return int(np.sum(s > rtol * s[0]))


def orthobasis(L, rtol=1e-11):
    L = np.asarray(L, float)
    if L.ndim == 1:
        L = L[:, None]
    if L.shape[1] == 0:
        return np.zeros((len(L), 0))
    U, s, _ = np.linalg.svd(L, full_matrices=False)
    if len(s) == 0 or s[0] == 0:
        return np.zeros((len(L), 0))
    return U[:, s > rtol * s[0]]


def residualize(Q, X):
    X = np.asarray(X, float)
    return X - Q @ (Q.T @ X)


def product_dictionary(X, orders=(2, 3)):
    X = np.asarray(X, float)
    d = X.shape[1]
    names = [S for k in orders for S in it.combinations(range(d), k)]
    Z = (
        np.column_stack([np.prod(X[:, S], axis=1) for S in names])
        if names
        else np.zeros((len(X), 0))
    )
    return Z, names


def orthogonal_pursuit(y, Z, lower, k=5, tol=1e-10):
    y = np.asarray(y, float)
    Z = np.asarray(Z, float)
    Q = orthobasis(lower)
    r0 = residualize(Q, y)
    Z0 = residualize(Q, Z)
    r = r0.copy()
    selected = []
    path = []
    for _ in range(k):
        if selected:
            Qs = orthobasis(Z0[:, selected])
            Znext = residualize(Qs, Z0)
        else:
            Znext = Z0
        norms = np.linalg.norm(Znext, axis=0)
        scores = np.full(Z.shape[1], -np.inf)
        valid = norms > tol
        valid[selected] = False
        if not np.any(valid):
            break
        scores[valid] = np.abs(Znext[:, valid].T @ r) / norms[valid]
        j = int(np.argmax(scores))
        if not np.isfinite(scores[j]) or scores[j] <= tol:
            break
        selected.append(j)
        beta, *_ = np.linalg.lstsq(Z0[:, selected], r0, rcond=None)
        r = r0 - Z0[:, selected] @ beta
        path.append(
            {
                "index": j,
                "discovery_score": float(scores[j]),
                "joint_beta": beta.tolist(),
                "residual_norm": float(np.linalg.norm(r)),
            }
        )
    return selected, path


def gaussian_joint_confirmation(y, selected_Z, lower, sigma, alpha=0.05):
    y = np.asarray(y, float)
    Z = np.asarray(selected_Z, float)
    if Z.ndim == 1:
        Z = Z[:, None]
    Q = orthobasis(lower)
    r = residualize(Q, y)
    V = residualize(Q, Z)
    p = V.shape[1]
    if p == 0:
        raise ValueError("No selected candidates")
    if numerical_rank(V) < p:
        raise ValueError("Selected innovations not jointly identifiable")
    beta, *_ = np.linalg.lstsq(V, r, rcond=None)
    Vpinv = np.linalg.pinv(V)
    se = sigma * np.linalg.norm(Vpinv, axis=1)
    zcrit = float(stats.norm.ppf(1.0 - alpha / (2 * p)))
    sig = np.abs(beta) > zcrit * se
    return {
        "beta": beta.tolist(),
        "se": se.tolist(),
        "lower": (beta - zcrit * se).tolist(),
        "upper": (beta + zcrit * se).tolist(),
        "bonferroni_significant": [bool(x) for x in sig],
    }


def exact_hinge_search(z, y, lower, gate=None, lo=None, hi=None, tol=1e-12):
    z = np.asarray(z, float)
    y = np.asarray(y, float)
    gate = np.ones_like(z) if gate is None else np.asarray(gate, float)
    Q = orthobasis(lower)
    r = residualize(Q, y)
    lo = float(np.min(z)) if lo is None else float(lo)
    hi = float(np.max(z)) if hi is None else float(hi)
    breaks = np.unique(np.r_[lo, z[(z > lo) & (z < hi)], hi])
    best = {"score": -np.inf, "threshold": None, "coefficient": None}

    def evaluate(t):
        h = gate * np.maximum(z - t, 0.0)
        hp = residualize(Q, h)
        norm = float(np.linalg.norm(hp))
        if norm <= tol:
            return
        value = float(abs(r @ hp) / norm)
        if value > best["score"]:
            best["score"] = value
            best["threshold"] = float(t)
            best["coefficient"] = float((r @ hp) / (hp @ hp))

    for t in breaks:
        evaluate(t)
    for left, right in zip(breaks[:-1], breaks[1:]):
        middle = 0.5 * (left + right)
        active = (z > middle).astype(float)
        v = residualize(Q, gate * z * active)
        w = residualize(Q, gate * active)
        alpha = float(r @ v)
        beta = float(r @ w)
        a = float(v @ v)
        b = float(v @ w)
        c = float(w @ w)
        num = beta * a - alpha * b
        den = beta * b - alpha * c
        if abs(den) > tol:
            t = num / den
            if left < t < right:
                evaluate(t)
        evaluate(middle)
    return best


def dual_l2(A, ell, tol=1e-8):
    A = np.asarray(A, float)
    ell = np.asarray(ell, float)
    v, *_ = np.linalg.lstsq(A.T, ell, rcond=None)
    resid = float(np.linalg.norm(A.T @ v - ell))
    if resid > tol * (1.0 + float(np.linalg.norm(ell))):
        return np.inf, None
    return float(np.linalg.norm(v)), v


def batched_worst_l2(A, targets, s=4, batch_size=4096):
    A = np.asarray(A, float)
    T = np.asarray(targets, float)
    if T.ndim == 1:
        T = T[:, None]
    n, m = A.shape
    p = T.shape[1]
    Q, R = np.linalg.qr(A, mode="complete")
    Q1 = Q[:, :m]
    K = Q[:, m:]
    R1 = R[:m, :]
    coeff = np.linalg.solve(R1.T, T)
    U0 = Q1 @ coeff
    base = np.sum(U0 ** 2, axis=0)
    if s == 0:
        return {
            "kappa": np.sqrt(base),
            "worst_D": [()] * p,
            "deletions_checked": 1,
            "min_relative_qr_diagonal": float("inf"),
        }
    worst2 = np.full(p, -np.inf)
    worst_D = [None] * p
    iterator = it.combinations(range(n), s)
    count = 0
    min_rel_diag = float("inf")
    while True:
        batch = list(it.islice(iterator, batch_size))
        if not batch:
            break
        D = np.asarray(batch, dtype=np.int64)
        KD = K[D]  # (B, s, n-m)
        rhs = U0[D]  # (B, s, p)
        KDt = KD.transpose(0, 2, 1)  # (B, n-m, s)
        _, small_R = np.linalg.qr(KDt, mode="reduced")  # (B, s, s)
        diag = np.abs(np.diagonal(small_R, axis1=1, axis2=2))
        ref = np.linalg.norm(KD, axis=(1, 2))
        rel = diag.min(axis=1) / np.maximum(ref, 1e-300)
        min_rel_diag = min(min_rel_diag, float(rel.min()))
        if np.any(rel < 1e-13):
            raise ArithmeticError("Near-singular deletion update; needs high-precision audit")
        z = np.linalg.solve(small_R.transpose(0, 2, 1), rhs)
        values2 = base[None, :] + np.sum(z ** 2, axis=1)
        for j in range(p):
            idx = int(np.argmax(values2[:, j]))
            if values2[idx, j] > worst2[j]:
                worst2[j] = float(values2[idx, j])
                worst_D[j] = tuple(int(x) for x in D[idx])
        count += len(D)
    expected = math.comb(n, s)
    assert count == expected
    return {
        "kappa": np.sqrt(worst2),
        "worst_D": worst_D,
        "deletions_checked": count,
        "min_relative_qr_diagonal": min_rel_diag,
    }


def verify_qr_vs_svd(A, targets, worst_Ds, s=4, n_fixed=16):
    T = np.asarray(targets, float)
    if T.ndim == 1:
        T = T[:, None]
    n = len(A)
    p = T.shape[1]
    # Also compute using QR for a set of predetermined deletions
    Q, R = np.linalg.qr(A, mode="complete")
    m = A.shape[1]
    Q1, K, R1 = Q[:, :m], Q[:, m:], R[:m, :]
    U0 = Q1 @ np.linalg.solve(R1.T, T)
    base = np.sum(U0 ** 2, axis=0)

    # Pick 16 evenly spaced deletion tuples from combinations(n, s)
    total = math.comb(n, s)
    step = max(1, total // n_fixed)
    fixed_Ds = []
    for idx, D in enumerate(it.combinations(range(n), s)):
        if idx % step == 0:
            fixed_Ds.append(D)
            if len(fixed_Ds) >= n_fixed:
                break
    check_Ds = list(dict.fromkeys(list(worst_Ds) + fixed_Ds))
    max_rel_err = 0.0
    for D in check_Ds:
        keep = np.ones(n, dtype=bool)
        keep[list(D)] = False
        AD = A[keep]
        KD = K[list(D)]
        _, small_R = np.linalg.qr(KD.T, mode="reduced")
        z = np.linalg.solve(small_R.T, U0[list(D)])
        k_qr = np.sqrt(base + np.sum(z ** 2, axis=0))
        for j in range(p):
            k_svd, _ = dual_l2(AD, T[:, j])
            rel = abs(float(k_qr[j]) - k_svd) / max(k_svd, 1e-12)
            max_rel_err = max(max_rel_err, rel)
    return max_rel_err, len(check_Ds)


# ======================================================================
# EXPERIMENT 1: SCHEMA-CYCLE-01
# ======================================================================
def run_exp1_schema_cycle():
    t0 = time.perf_counter()
    # 1A. 3x3 permutation matrices
    perms = list(it.permutations(range(3)))
    X = np.array([np.eye(3, dtype=int)[list(p)] for p in perms])
    M = np.hstack([X.sum(axis=1), X.sum(axis=2)])
    target = X.reshape(6, -1)
    a = np.array([1, 3, 9])
    b = np.array([0, 1, 2])
    binding = np.einsum("i,nij,j->n", a, X, b)
    additive = np.sum(X * (a[:, None] + b[None, :]), axis=(1, 2))
    margin_audit = fiber_audit(M, target)

    # Length-7 binary simplex code (e=1, a=1 -> min dist 4)
    words = np.array(list(it.product([0, 1], repeat=3)))
    simplex = (words[:6] @ words[1:].T) % 2
    pair_dists = [
        int(np.count_nonzero(simplex[i] != simplex[j]))
        for i, j in it.combinations(range(6), 2)
    ]
    simplex_ok = 0
    simplex_total = 0
    for i, word in enumerate(simplex):
        for erased in range(7):
            kept = np.arange(7) != erased
            for flipped in [-1] + list(np.flatnonzero(kept)):
                obs = word.copy()
                if flipped >= 0:
                    obs[flipped] ^= 1
                d = np.count_nonzero(simplex[:, kept] != obs[kept], axis=1)
                simplex_total += 1
                if int(np.sum(d == d.min())) == 1 and int(np.argmin(d)) == i:
                    simplex_ok += 1

    # Also verify separation MILP on simplex columns for e=1, a=1 -> needs all 7 columns!
    H_sep = np.array(
        [(simplex[i] != simplex[j]).astype(float) for i, j in it.combinations(range(6), 2)]
    )
    milp_res = optimize.milp(
        c=np.ones(7),
        integrality=np.ones(7),
        bounds=optimize.Bounds(np.zeros(7), np.ones(7)),
        constraints=optimize.LinearConstraint(H_sep, lb=np.full(len(H_sep), 4.0), ub=np.inf),
    )
    milp_min_cols = int(round(milp_res.fun)) if milp_res.success else -1

    # 1B. FD recovery collapse (2-row nonnegative integer groups summing to 2)
    groups_unrestricted = np.array([[0, 2], [1, 1], [2, 0]])
    M_grp = np.column_stack([np.full(3, 2), groups_unrestricted.sum(axis=1)])
    T_max = groups_unrestricted.max(axis=1)
    fd_unrestricted_audit = fiber_audit(M_grp, T_max)
    # FD X -> Y forces equal values within group -> only [1, 1] is admissible
    groups_fd = np.array([[1, 1]])
    M_fd = np.array([[2, 2]])
    T_fd = np.array([1])
    fd_restricted_audit = fiber_audit(M_fd, T_fd)

    # 1C. Typed missingness NULL conflation & LEFT JOIN tag repair
    # Encode states: bot=-999, 0=0, 1=1
    states = np.array([-999, 0, 1])
    coalesced = np.where(states == -999, 0, states)
    tagged = np.column_stack([coalesced, (states == -999).astype(int)])
    coalesce_audit = fiber_audit(coalesced, states)
    tag_audit = fiber_audit(tagged, states)
    # LEFT JOIN 3 states: 0=absent, 1=present_null, 2=present_zero
    lj_states = np.array([0, 1, 2])
    lj_val_null_only = np.array([1, 1, 0])  # cannot separate absent vs present_null
    lj_two_bits = np.array([[0, 0], [1, 1], [1, 0]])  # (b_match, b_null)
    lj_one_bit_audit = fiber_audit(lj_val_null_only, lj_states)
    lj_two_bit_audit = fiber_audit(lj_two_bits, lj_states)

    # 1D. Discrete Shannon vs Hartley cuts
    def entropy_bits(prob):
        p = np.asarray(prob, float)
        p = p[p > 0]
        return float(-(p * np.log2(p)).sum())

    def discrete_cuts(arr, prob):
        arr = np.asarray(arr)
        prob = np.asarray(prob, float)
        prob = prob / prob.sum()
        k = arr.shape[1]
        hX = entropy_bits(prob)
        shannon, hartley = {}, {}
        for mask in range(1 << k):
            outside = [j for j in range(k) if not ((mask >> j) & 1)]
            if outside:
                _, grp = np.unique(arr[:, outside], axis=0, return_inverse=True)
            else:
                grp = np.zeros(len(arr), dtype=int)
            masses = np.bincount(grp, weights=prob)
            sizes = np.bincount(grp)
            shannon[mask] = hX - entropy_bits(masses)
            hartley[mask] = float(np.log2(sizes.max()))
        return shannon, hartley

    def min_supermod_slack(cuts):
        return float(min(cuts[a & b] + cuts[a | b] - cuts[a] - cuts[b] for a in cuts for b in cuts))

    tri = np.array([[0, 0], [0, 1], [1, 0]])
    sh3, ha3 = discrete_cuts(tri, np.ones(3) / 3.0)
    tri_shannon_slack = min_supermod_slack(sh3)
    tri_hartley_slack = min_supermod_slack(ha3)

    # 200 random 4-source schemas, seed=26001
    rng_s = make_rng(26001)
    cube4 = np.array(list(it.product([0, 1], repeat=4)))
    min_shannon_200 = float("inf")
    hartley_violations_200 = 0
    for _ in range(200):
        sz = int(rng_s.integers(3, 16))
        idx = rng_s.choice(16, size=sz, replace=False)
        w = rng_s.exponential(1.0, size=sz)
        sh, ha = discrete_cuts(cube4[idx], w)
        min_shannon_200 = min(min_shannon_200, min_supermod_slack(sh))
        if min_supermod_slack(ha) < -1e-10:
            hartley_violations_200 += 1

    # 1E. Regime-2 Generic Cut Theorem (Theorem 7)
    H = np.array([[1.0, 0.0, 0.0]])
    W_fams = [
        np.array([[1.0, 1.0, 0.0], [0.0, 0.0, 1.0]]),
        np.array([[1.0, -1.0, 0.0], [0.0, 0.0, 1.0]]),
    ]

    def regime2_eval(b_vec):
        R_min, RH_min = 10**9, 10**9
        for mask in range(4):
            S = [j for j in range(2) if (mask >> j) & 1]
            b_out = sum(b_vec[j] for j in range(2) if j not in S)
            WS = np.vstack([W_fams[j] for j in S]) if S else np.zeros((0, 3))
            rS = numerical_rank(WS)
            rHS = numerical_rank(np.vstack([H, WS]) if len(WS) else H)
            R_min = min(R_min, rS + b_out)
            RH_min = min(RH_min, rHS + b_out)
        return R_min, RH_min

    R_11, RH_11 = regime2_eval((1, 1))
    R_21, RH_21 = regime2_eval((2, 1))

    # 1F. Theorem 17 Exact Ternary-Noise Minimax Decoder (all 243 clean states x all attacks)
    Z_all = np.array(list(it.product((-1, 0, 1), repeat=5)), dtype=int)
    radii_all = np.array(
        [
            0.0
            if np.all(z == 0)
            else (1.0 if max(int(np.sum(z == -1)), int(np.sum(z == 1))) >= 3 else 0.5)
            for z in Z_all
        ]
    )

    def ternary_decode(y_vec):
        # Fast exact vectorized conflict-cover interval intersection
        # diff[k, i] = y[i] - Z_all[k, i]
        poss = y_vec[None, :] - Z_all  # (243, 5)
        lo, hi = -np.inf, np.inf
        found = False
        # Candidate theta must appear >= 4 times in a row of poss;
        # checking row's sorted elements: if >=4 equal, either element 0==3 or 1==4!
        ps = np.sort(poss, axis=1)
        m1 = ps[:, 0] == ps[:, 3]
        m2 = ps[:, 1] == ps[:, 4]
        valid = m1 | m2
        idxs = np.flatnonzero(valid)
        if len(idxs) == 0:
            raise ValueError("No compatible explanation")
        thetas = ps[idxs, 2].astype(float)
        rs = radii_all[idxs]
        lo = float(np.max(thetas - rs))
        hi = float(np.min(thetas + rs))
        if lo > hi + 1e-12:
            raise ArithmeticError(f"Empty interval [{lo}, {hi}]")
        return 0.5 * (lo + hi)

    worst_err_minimax = np.zeros(len(Z_all))
    worst_err_median = np.zeros(len(Z_all))
    attack_vals = (-10, -2, -1, 0, 1, 2, 10)
    for idx, z in enumerate(Z_all):
        w_mm = 0.0
        w_md = 0.0
        for pos in range(5):
            for val in attack_vals:
                y = z.copy()
                y[pos] = val
                est_mm = ternary_decode(y)
                est_md = float(np.median(y))
                w_mm = max(w_mm, abs(est_mm))
                w_md = max(w_md, abs(est_md))
        worst_err_minimax[idx] = w_mm
        worst_err_median[idx] = w_md

    R_minimax = float(np.mean(worst_err_minimax))
    R_median = float(np.mean(worst_err_median))

    elapsed = time.perf_counter() - t0
    return {
        "elapsed_seconds": round(elapsed, 3),
        "n_unique_margins": int(len(np.unique(M, axis=0))),
        "margin_audit": margin_audit,
        "n_unique_binding": int(len(np.unique(binding))),
        "n_unique_additive": int(len(np.unique(additive))),
        "simplex_shape": list(simplex.shape),
        "simplex_min_distance": int(min(pair_dists)),
        "simplex_exhaustive_ok": f"{simplex_ok}/{simplex_total}",
        "milp_min_cols_e1_a1": milp_min_cols,
        "fd_unrestricted": fd_unrestricted_audit,
        "fd_restricted": fd_restricted_audit,
        "coalesce_audit": coalesce_audit,
        "tag_audit": tag_audit,
        "left_join_1bit": lj_one_bit_audit,
        "left_join_2bit": lj_two_bit_audit,
        "tri_shannon_c1": sh3[1],
        "tri_shannon_c2": sh3[2],
        "tri_shannon_c12": sh3[3],
        "tri_shannon_slack": tri_shannon_slack,
        "tri_hartley_slack": tri_hartley_slack,
        "random200_min_shannon_slack": min_shannon_200,
        "random200_hartley_violations": hartley_violations_200,
        "regime2_b11": {"R": R_11, "R_H": RH_11, "generic_ok": R_11 == RH_11},
        "regime2_b21": {"R": R_21, "R_H": RH_21, "generic_ok": R_21 == RH_21},
        "ternary_minimax_risk": R_minimax,
        "ternary_exact_172_243": 172.0 / 243.0,
        "ternary_minimax_err": abs(R_minimax - 172.0 / 243.0),
        "ternary_median_risk": R_median,
        "ternary_exact_212_243": 212.0 / 243.0,
        "ternary_rel_gain_over_median": (R_median - R_minimax) / R_median,
    }


# ======================================================================
# EXPERIMENT 2: INV-MIXTURE-02
# ======================================================================
def run_exp2_inv_mixture():
    t0 = time.perf_counter()
    rng_disc = make_rng(1701)
    rng_conf = make_rng(1701 + 1000)
    rng_test = make_rng(1701 + 2000)
    rng_null = make_rng(1701 + 3000)

    X = np.array(list(it.product([-1.0, 1.0], repeat=10)))
    N = len(X)
    chi_A = X[:, 0] * X[:, 1] * X[:, 2]
    chi_B = X[:, 3] * X[:, 4] * X[:, 5]
    F = chi_A + 0.5 * chi_B
    baseline = 2.0 * X[:, 9]

    sign_matches_chiA = bool(np.array_equal(np.sign(F), chi_A))
    lower_prod, _ = product_dictionary(X, orders=(1, 2))
    max_lower_corr = float(np.max(np.abs(lower_prod.T @ F)))

    L = np.column_stack([np.ones(N), X[:, 9]])
    Z, names = product_dictionary(X, orders=(3,))

    y_disc = baseline + F + rng_disc.normal(size=N)
    selected, path = orthogonal_pursuit(y_disc, Z, L, k=2)
    selected_names = [list(names[j]) for j in selected]

    y_conf = baseline + F + rng_conf.normal(size=N)
    conf = gaussian_joint_confirmation(y_conf, Z[:, selected], L, sigma=1.0, alpha=0.05)

    y_test = baseline + F + rng_test.normal(size=N)
    pred_inv = baseline + Z[:, selected] @ np.array(conf["beta"])
    pred_sc_clean = baseline + F
    pred_sc_shift = baseline - F
    mse = lambda p: float(np.mean((y_test - p) ** 2))

    # Semantic equality check on first null rep: full orthogonal_pursuit vs fast orthogonal projection
    Q_L = orthobasis(L)
    Z_orth = residualize(Q_L, Z)
    Z_unit = Z_orth / np.linalg.norm(Z_orth, axis=0)
    zcrit = float(stats.norm.ppf(1.0 - 0.05 / 4.0))

    null_reps = 200
    false_confirmations = 0
    semantic_eq_ok = None
    for rep in range(null_reps):
        yd = baseline + rng_null.normal(size=N)
        yc = baseline + rng_null.normal(size=N)
        rd = residualize(Q_L, yd)
        scores = np.abs(Z_unit.T @ rd)
        fast_chosen = list(np.argsort(scores)[::-1][:2])
        if rep == 0:
            slow_chosen, _ = orthogonal_pursuit(yd, Z, L, k=2)
            semantic_eq_ok = (set(fast_chosen) == set(slow_chosen))
        res_null = gaussian_joint_confirmation(yc, Z[:, fast_chosen], L, sigma=1.0, alpha=0.05)
        false_confirmations += int(any(res_null["bonferroni_significant"]))

    p_null_exact = 1.0 - (1.0 - 0.025) ** 2
    binom_tail = float(stats.binom.sf(false_confirmations - 1, null_reps, p_null_exact))

    # Map confirmed coefficients to true support
    true_map = {(0, 1, 2): 1.0, (3, 4, 5): 0.5}
    coef_errors = [
        abs(conf["beta"][i] - true_map.get(tuple(selected_names[i]), 0.0))
        for i in range(len(selected_names))
    ]

    elapsed = time.perf_counter() - t0
    return {
        "elapsed_seconds": round(elapsed, 3),
        "sign_equals_chiA": sign_matches_chiA,
        "max_1st_2nd_order_corr": max_lower_corr,
        "selected": selected_names,
        "true_support": [[0, 1, 2], [3, 4, 5]],
        "confirmation": conf,
        "max_coef_error": float(max(coef_errors)),
        "mse_baseline": mse(baseline),
        "mse_shortcut_clean": mse(pred_sc_clean),
        "mse_shortcut_shift": mse(pred_sc_shift),
        "mse_invariant": mse(pred_inv),
        "semantic_eq_fast_vs_pursuit": semantic_eq_ok,
        "null_reps": null_reps,
        "null_false_confirmations": false_confirmations,
        "null_exact_per_rep_prob": p_null_exact,
        "null_exact_binom_upper_tail": binom_tail,
    }


# ======================================================================
# EXPERIMENT 3: HINGE-REGIME-03
# ======================================================================
def run_exp3_hinge_regime():
    t0 = time.perf_counter()
    rng_hi = make_rng(1702)
    rng_null = make_rng(1702 + 5000)
    rng_sweep = make_rng(26003)

    repeats = 32
    grid = np.arange(-10, 11) / 10.0
    z = np.tile(np.repeat(grid, repeats), 2)
    b = np.repeat([-1.0, 1.0], len(grid) * repeats)
    L = np.column_stack([np.ones(len(z)), b, z, z**2, b * z, b * z**2])
    Q = orthobasis(L)
    thresholds = grid[1:-1]
    H = np.column_stack([b * np.maximum(z - t, 0.0) for t in thresholds])
    HP = residualize(Q, H)
    truth_index = int(np.argmin(np.abs(thresholds - 0.3)))
    signal = HP[:, truth_index]

    proj_lower_norm = float(np.linalg.norm(Q.T @ signal))
    noiseless = exact_hinge_search(z, 2.0 * b + signal, L, gate=b)

    unit = HP / np.linalg.norm(HP, axis=0)
    correlations = np.abs(unit.T @ signal)
    competitor = float(np.max(np.delete(correlations, truth_index)))
    gap = float(correlations[truth_index] - competitor)
    sigma = min(0.05, gap / 12.0)

    y = 2.0 * b + signal + sigma * rng_hi.normal(size=len(z))
    scores = np.abs(unit.T @ residualize(Q, y))
    best_grid = int(np.argmax(scores))
    continuous = exact_hinge_search(z, y, L, gate=b)

    y_conf = 2.0 * b + signal + sigma * rng_hi.normal(size=len(z))
    conf = gaussian_joint_confirmation(y_conf, H[:, [best_grid]], L, sigma=sigma, alpha=0.05)
    z_err_in_se = abs(conf["beta"][0] - 1.0) / conf["se"][0]

    # Negative control 1: noiseless lower-order only
    null_lower_sig = 2.0 * b + z + z**2 + b * z
    null_lower_resid_norm = float(np.linalg.norm(residualize(Q, null_lower_sig)))

    # Negative control 2: 200 noisy null replicates (h_* = 0) checking held-out confirmation calibration
    null_hinge_false = 0
    for _ in range(200):
        yd = 2.0 * b + sigma * rng_null.normal(size=len(z))
        yc = 2.0 * b + sigma * rng_null.normal(size=len(z))
        sc = np.abs(unit.T @ residualize(Q, yd))
        bg = int(np.argmax(sc))
        cnull = gaussian_joint_confirmation(yc, H[:, [bg]], L, sigma=sigma, alpha=0.05)
        null_hinge_false += int(cnull["bonferroni_significant"][0])

    # Analytical SNR boundary sweep (seed=26003, reps=4096)
    truth_vec = unit[:, truth_index]
    lam = float(np.linalg.norm(signal))
    c_all = np.clip(np.abs(unit.T @ truth_vec), 0.0, 1.0)
    corr = c_all[np.arange(len(c_all)) != truth_index]
    dmin = float(lam * np.sqrt((1.0 - corr.max()) / 2.0))
    mean_scores = unit.T @ signal

    reps = 4096
    sweep = []
    max_band_violation = 0.0
    for scale in (0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0):
        sig_s = scale * dmin
        pminus = stats.norm.cdf(-lam * np.sqrt((1.0 - corr) / 2.0) / sig_s)
        pplus = stats.norm.cdf(-lam * np.sqrt((1.0 + corr) / 2.0) / sig_s)
        pair_err = pminus + pplus - 2.0 * pminus * pplus
        th_lo = float(max(0.0, 1.0 - pair_err.sum()))
        th_hi = float(1.0 - pair_err.max())
        success = 0
        for start in range(0, reps, 256):
            batch = min(256, reps - start)
            noise = rng_sweep.normal(size=(unit.shape[0], batch))
            sc_mat = mean_scores[:, None] + sig_s * (unit.T @ noise)
            winners = np.argmax(np.abs(sc_mat), axis=0)
            success += int(np.sum(winners == truth_index))
        emp = success / reps
        viol = max(0.0, th_lo - emp, emp - th_hi)
        max_band_violation = max(max_band_violation, viol)
        sweep.append(
            {
                "sigma_over_dmin": scale,
                "sigma": sig_s,
                "empirical_success": emp,
                "theory_lower": th_lo,
                "theory_upper": th_hi,
                "band_violation": viol,
            }
        )

    elapsed = time.perf_counter() - t0
    return {
        "elapsed_seconds": round(elapsed, 3),
        "proj_lower_norm": proj_lower_norm,
        "noiseless_threshold": noiseless["threshold"],
        "noiseless_score": noiseless["score"],
        "high_snr_sigma": sigma,
        "high_snr_grid_threshold": float(thresholds[best_grid]),
        "high_snr_grid_score": float(scores[best_grid]),
        "high_snr_continuous_threshold": continuous["threshold"],
        "high_snr_continuous_score": continuous["score"],
        "high_snr_confirmation": conf,
        "high_snr_coef_error_in_se": float(z_err_in_se),
        "null_lower_resid_norm": null_lower_resid_norm,
        "null_hinge_false_confirmations_200": null_hinge_false,
        "dmin": dmin,
        "max_band_violation": max_band_violation,
        "snr_sweep": sweep,
    }


# ======================================================================
# EXPERIMENT 4: STABLE-CUT-04 (Parts A, B, and Real even30.json Part C)
# ======================================================================
def run_exp4_stable_cut():
    t0 = time.perf_counter()
    m = 26
    s = 4
    ell_e1 = np.eye(m)[0]

    # Part A: Exact chi^2_{1,7,11} KS test (seed=1703, reps=2000)
    rng_a = make_rng(1703)
    part_a = {}
    for n in (30, 36, 40):
        vals = np.empty(2000)
        for i in range(2000):
            A = rng_a.normal(size=(n, m)) / math.sqrt(m)
            # Last 4 rows deleted -> A[:-4]
            # Use thin QR for speed & accuracy: kappa^2 = ||R^{-T} ell||^2
            _, R = np.linalg.qr(A[:-s], mode="reduced")
            w = np.linalg.solve(R.T, ell_e1)
            k2 = float(np.dot(w, w))
            vals[i] = m / k2
        df = n - s - m + 1
        ks = stats.kstest(vals, stats.chi2(df).cdf)
        part_a[str(n)] = {
            "df": df,
            "ks_stat": float(ks.statistic),
            "p_value": float(ks.pvalue),
            "sample_median": float(np.median(vals)),
            "pop_median": float(stats.chi2(df).median()),
        }

    # Part B: Nested Gaussian 30/36/40 + adversarial orthogonal surplus (seed=101703)
    rng_b = make_rng(101703)
    A40 = rng_b.normal(size=(40, m)) / math.sqrt(m)
    A30 = A40[:30]
    A36 = A40[:36]

    r30 = batched_worst_l2(A30, ell_e1, s=s)
    r36 = batched_worst_l2(A36, ell_e1, s=s)
    r40 = batched_worst_l2(A40, ell_e1, s=s)

    k30, D30 = float(r30["kappa"][0]), r30["worst_D"][0]
    k36, D36 = float(r36["kappa"][0]), r36["worst_D"][0]
    k40, D40 = float(r40["kappa"][0]), r40["worst_D"][0]

    # Adversarial orthogonal surplus on worst deletion D30
    keep = np.ones(30, dtype=bool)
    keep[list(D30)] = False
    AJ = A30[keep]
    u = np.linalg.solve(AJ.T, ell_e1)
    v = np.linalg.solve(AJ, u)
    v = v / np.linalg.norm(v)
    extra = rng_b.normal(size=(10, m)) / math.sqrt(m)
    extra = extra - np.outer(extra @ v, v)
    A_adv = np.vstack([A30, extra])
    r_adv = batched_worst_l2(A_adv, ell_e1, s=s)
    k_adv, D_adv = float(r_adv["kappa"][0]), r_adv["worst_D"][0]

    # Cross-check QR vs SVD for Part B banks
    xc_b = {
        "30": verify_qr_vs_svd(A30, ell_e1, [D30], s=s)[0],
        "36": verify_qr_vs_svd(A36, ell_e1, [D36], s=s)[0],
        "40": verify_qr_vs_svd(A40, ell_e1, [D40], s=s)[0],
        "adv": verify_qr_vs_svd(A_adv, ell_e1, [D_adv], s=s)[0],
    }

    part_b = {
        "kappa30": k30,
        "kappa36": k36,
        "kappa40": k40,
        "worst_D30": list(D30),
        "worst_D36": list(D36),
        "worst_D40": list(D40),
        "ratio_30_to_40": k30 / k40,
        "kappa_adversarial": k_adv,
        "worst_D_adversarial": list(D_adv),
        "rel_adversarial_change": abs(k_adv - k30) / k30,
        "max_added_row_critical_proj": float(np.max(np.abs(extra @ v))),
        "qr_vs_svd_max_rel_err": xc_b,
    }

    # Part C: Real even30.json 5 even families (fresh seeds!)
    actual_sha = sha256_file(EVEN30_PATH)
    assert actual_sha == EXPECTED_EVEN30_SHA256, f"SHA mismatch: {actual_sha}"
    jdata = json.load(open(EVEN30_PATH))
    miss = [c for k_ord in (3, 5) for c in it.combinations(range(6), k_ord)]
    ix = {sum(1 << i for i in c): idx for idx, c in enumerate(miss)}

    def build_fam(terms):
        L_norm = sum(abs(val) for val in terms.values())
        R = np.zeros((6, 26))
        for i in range(6):
            for c_key, coeff in terms.items():
                st = int(c_key) ^ (1 << i)
                if st in ix:
                    R[i, ix[st]] += coeff / L_norm / 2.0
        return R

    Fm = [build_fam(t) for t in jdata["terms"]]
    F_frob = [float(np.linalg.norm(F, "fro")) for F in Fm]

    # Exact private cut enumeration across all 32 subsets
    cuts = {}
    private_bases = {}
    for mask in range(1, 32):
        T = tuple(idx for idx in range(5) if (mask >> idx) & 1)
        outside = [Fm[idx] for idx in range(5) if idx not in T]
        W_out = np.vstack(outside) if outside else np.zeros((0, 26))
        if len(W_out) == 0:
            cT = 26
            QT = np.eye(26)
        else:
            _, sv, Vt = np.linalg.svd(W_out, full_matrices=True)
            rk = int(np.sum(sv > 1e-11 * sv[0]))
            cT = 26 - rk
            QT = Vt[rk:].T
        cuts[T] = cT
        if cT > 0:
            private_bases[T] = QT

    alloc_map = {
        "30": [6, 6, 6, 6, 6],
        "38": [6, 8, 8, 8, 8],
        "35": [7, 7, 7, 7, 7],
        "40": [8, 8, 8, 8, 8],
    }
    min_surplus_by_alloc = {
        name: int(min(sum(al[j] for j in T) - s - cT for T, cT in cuts.items() if cT > 0))
        for name, al in alloc_map.items()
    }

    # Canonical private-0 target and archived m123
    Q0 = private_bases[(0,)]
    P0 = Q0 @ Q0.T
    i_star = int(np.argmax(np.diag(P0)))
    ell_priv0 = P0[:, i_star] / np.linalg.norm(P0[:, i_star])
    ell_m123 = np.zeros(26)
    ell_m123[ix[0b111]] = 1.0
    m123_priv0_proj = float(np.linalg.norm(P0 @ ell_m123))
    targets_c = np.column_stack([ell_priv0, ell_m123])

    # Exploratory diagnostic on frozen even30 worst singular direction
    W_frozen = [np.array(w, float) / jdata["denominator"] for w in jdata["weights"]]
    M_frozen = np.vstack([w @ f for w, f in zip(W_frozen, Fm)])
    dels30 = np.array(list(it.combinations(range(30), 4)))
    worst_smin = float("inf")
    worst_D_frozen = None
    for q in range(0, len(dels30), 5000):
        d_blk = dels30[q : q + 5000]
        kp = np.ones((len(d_blk), 30), bool)
        kp[np.arange(len(d_blk))[:, None], d_blk] = False
        A_blk = M_frozen[np.nonzero(kp)[1].reshape(len(d_blk), 26)]
        sv = np.linalg.svd(A_blk, compute_uv=False)
        loc_i = int(np.argmin(sv[:, -1]))
        if float(sv[loc_i, -1]) < worst_smin:
            worst_smin = float(sv[loc_i, -1])
            worst_D_frozen = tuple(int(x) for x in d_blk[loc_i])
    kp_f = np.ones(30, bool)
    kp_f[list(worst_D_frozen)] = False
    _, _, Vt_f = np.linalg.svd(M_frozen[kp_f])
    v_star = Vt_f[-1]
    frozen_attr = {
        "worst_D": list(worst_D_frozen),
        "sigma_min": worst_smin,
        "singleton_cuts": {},
    }
    for j_idx in range(5):
        Qj = private_bases[(j_idx,)]
        rows_j = list(range(6 * j_idx, 6 * (j_idx + 1)))
        surv_j = [r for r in rows_j if r not in worst_D_frozen]
        alpha_j = float(np.sum((Qj.T @ v_star) ** 2))
        beta_j = (
            float(np.linalg.svd(M_frozen[surv_j] @ Qj, compute_uv=False)[-1])
            if len(surv_j) >= 2
            else 0.0
        )
        lam_j = float(np.linalg.eigvalsh((M_frozen[rows_j] @ Qj).T @ (M_frozen[rows_j] @ Qj))[0])
        energy_j = float(np.sum((M_frozen[surv_j] @ v_star) ** 2))
        frozen_attr["singleton_cuts"][str(j_idx)] = {
            "deleted_in_family": len(rows_j) - len(surv_j),
            "alpha_T": alpha_j,
            "beta_T": beta_j,
            "lambda_T": lam_j,
            "surviving_energy": energy_j,
        }

    # Fresh 5 seeds under canonical Gaussian family law
    fresh_seeds = (621731, 621743, 621757, 621761, 621779)
    seed_results = []
    max_qr_svd_err_c = 0.0
    max_lb_violation = 0.0
    max_local30_38_diff = 0.0
    for sd in fresh_seeds:
        rng_c = make_rng(sd)
        # Generate 8 rows per family once (common random numbers)
        fam_rows = []
        for j_idx in range(5):
            G = rng_c.normal(size=(8, 6))
            fam_rows.append((G @ Fm[j_idx]) / F_frob[j_idx])
        srec = {"seed": sd, "banks": {}}
        for bname, alloc in alloc_map.items():
            M_bank = np.vstack([fam_rows[j][: alloc[j]] for j in range(5)])
            res_b = batched_worst_l2(M_bank, targets_c, s=s)
            xc_err, _ = verify_qr_vs_svd(M_bank, targets_c, res_b["worst_D"], s=s)
            max_qr_svd_err_c = max(max_qr_svd_err_c, xc_err)

            # Exact local private-0 lower bound over family-0 rows only
            A0_priv = fam_rows[0][: alloc[0]] @ Q0  # (alloc[0], 2)
            ell0_loc = Q0.T @ ell_priv0
            k_loc_max = 0.0
            for D_loc in it.combinations(range(alloc[0]), s):
                kp_l = np.ones(alloc[0], bool)
                kp_l[list(D_loc)] = False
                kl, _ = dual_l2(A0_priv[kp_l], ell0_loc)
                k_loc_max = max(k_loc_max, kl)

            kp0 = float(res_b["kappa"][0])
            km123 = float(res_b["kappa"][1])
            lb_viol = max(0.0, (k_loc_max - kp0) / max(kp0, 1e-12))
            max_lb_violation = max(max_lb_violation, lb_viol)
            srec["banks"][bname] = {
                "kappa_priv0": kp0,
                "kappa_m123": km123,
                "local_priv0_lb": k_loc_max,
                "qr_vs_svd_rel_err": xc_err,
            }
        # Track identical local priv0 bound for 30 vs 38
        d30_38 = abs(
            srec["banks"]["30"]["local_priv0_lb"] - srec["banks"]["38"]["local_priv0_lb"]
        )
        max_local30_38_diff = max(max_local30_38_diff, d30_38)
        srec["R_priv_38_over_35"] = (
            srec["banks"]["38"]["kappa_priv0"] / srec["banks"]["35"]["kappa_priv0"]
        )
        srec["R_123_30_over_38"] = (
            srec["banks"]["30"]["kappa_m123"] / srec["banks"]["38"]["kappa_m123"]
        )
        seed_results.append(srec)

    R_priv_list = [r["R_priv_38_over_35"] for r in seed_results]
    R_123_list = [r["R_123_30_over_38"] for r in seed_results]

    elapsed = time.perf_counter() - t0
    return {
        "elapsed_seconds": round(elapsed, 3),
        "even30_sha256": actual_sha,
        "part_a_chi2_ks": part_a,
        "part_b_nested_gaussian": part_b,
        "part_c_even30_local_surplus": {
            "singleton_private_dims": [cuts[(j,)] for j in range(5)],
            "min_surplus_by_alloc": min_surplus_by_alloc,
            "i_star_canonical": i_star,
            "m123_priv0_proj": m123_priv0_proj,
            "frozen_even30_singular_attribution": frozen_attr,
            "fresh_seeds": seed_results,
            "R_priv_list": R_priv_list,
            "median_R_priv": float(np.median(R_priv_list)),
            "all_5_R_priv_gt_1": bool(all(x > 1.0 for x in R_priv_list)),
            "R_123_list": R_123_list,
            "median_R_123": float(np.median(R_123_list)),
            "max_qr_vs_svd_rel_err": max_qr_svd_err_c,
            "max_local_lb_violation": max_lb_violation,
            "max_local30_38_diff": max_local30_38_diff,
        },
    }


# ======================================================================
# EXPERIMENT 5: CORR-ENV-05
# ======================================================================
def fit_basis_spec(B, degree=2, quantiles=(0.2, 0.4, 0.6, 0.8)):
    B = np.asarray(B, float)
    if B.ndim == 1:
        B = B[:, None]
    center = B.mean(axis=0)
    scale = B.std(axis=0)
    scale[scale < 1e-12] = 1.0
    Z = (B - center) / scale
    knots = np.quantile(Z, quantiles, axis=0)
    return {"center": center, "scale": scale, "knots": knots, "degree": degree}


def transform_basis(B, spec, pairwise=True):
    B = np.asarray(B, float)
    if B.ndim == 1:
        B = B[:, None]
    Z = (B - spec["center"]) / spec["scale"]
    n, d = Z.shape
    cols = [np.ones(n)]
    for j in range(d):
        z = Z[:, j]
        for q in range(1, spec["degree"] + 1):
            cols.append(z**q)
        for knot in spec["knots"][:, j]:
            cols.append(np.maximum(z - knot, 0.0))
    if pairwise:
        for i, j in it.combinations(range(d), 2):
            cols.append(Z[:, i] * Z[:, j])
    return np.column_stack(cols)


def crossfit_innovations(B, y, Phi, folds, degree=2, ridge=0.0):
    B = np.asarray(B, float)
    y = np.asarray(y, float)
    Phi = np.asarray(Phi, float)
    folds = np.asarray(folds)
    targets = np.column_stack([y, Phi])
    fitted = np.empty_like(targets, dtype=float)
    val_mses = []
    for k in np.unique(folds):
        tr = folds != k
        va = folds == k
        spec = fit_basis_spec(B[tr], degree=degree)
        Ltr = transform_basis(B[tr], spec)
        Lva = transform_basis(B[va], spec)
        if ridge == 0.0:
            coef = np.linalg.lstsq(Ltr, targets[tr], rcond=None)[0]
        else:
            pen = np.eye(Ltr.shape[1])
            pen[0, 0] = 0.0
            coef = np.linalg.solve(Ltr.T @ Ltr + ridge * pen, Ltr.T @ targets[tr])
        fitted[va] = Lva @ coef
        val_mses.append(np.mean((targets[va] - fitted[va]) ** 2, axis=0))
    resid = targets - fitted
    r = resid[:, 0]
    Z = resid[:, 1:]
    num = Z.T @ r
    den = np.sum(Z**2, axis=0)
    beta = np.divide(num, den, out=np.full(len(den), np.nan), where=den > 1e-12)
    return {
        "response_residual": r,
        "probe_innovations": Z,
        "innovation_var": den / len(y),
        "score": num / len(y),
        "residual_slope": beta,
        "mean_val_mse": np.mean(val_mses, axis=0),
    }


def corr_env_dgp(rng, n, rho, null=False):
    def signs():
        return rng.choice(np.array([-1.0, 1.0]), size=n)

    B = rng.uniform(-1.0, 1.0, size=n)
    V = rng.uniform(-0.5, 0.5, size=n)
    A = rng.uniform(0.75, 1.25, size=n)
    I, C, D, J, K, Z, xi = [signs() for _ in range(7)]
    Q = np.where(rng.random(n) < (1.0 + rho) / 2.0, 1.0, -1.0)
    X1 = I * A
    X2 = np.arctanh(V + 0.03 * Z) / X1
    X3 = V
    phantom = np.tanh(X1 * X2)
    U_B = math.sqrt(45.0) / 2.0 * (B**2 - 1.0 / 3.0)
    U_V = math.sqrt(12.0) * V
    L = 2.0 * U_B + 2.0 * U_V
    G = I * C * D
    S = L + Q * G
    y = L + (0.0 if null else G) + 0.25 * xi
    signs5 = np.column_stack([np.sign(X1), C, D, J, K])
    triples = list(it.combinations(range(5), 3))
    products = np.column_stack([np.prod(signs5[:, t], axis=1) for t in triples])
    Phi = np.column_stack([B**2, phantom / 0.03, S, products])
    names = ["B_squared", "phantom", "shortcut"] + [f"triple_{t}" for t in triples]
    lower = np.column_stack([np.ones(n), B, B**2, X3])
    return {
        "B": np.column_stack([B, X3]),
        "lower": lower,
        "Phi": Phi,
        "names": names,
        "y": y,
        "L": L,
        "G": G,
        "S": S,
        "phantom_identity_error": float(np.max(np.abs(phantom - V - 0.03 * Z))),
    }


def env_confirmation(data, alpha=0.01, sigma2=17.0 / 16.0, n_env=3):
    L = data["lower"]
    Y = data["y"]
    Phi = data["Phi"]
    Q, _ = np.linalg.qr(L, mode="reduced")
    r = Y - Q @ (Q.T @ Y)
    Z = Phi - Q @ (Q.T @ Phi)
    ss = np.sum(Z * Z, axis=0)
    K = n_env * Phi.shape[1]
    valid = ss > 1e-12
    beta = np.full(Phi.shape[1], np.nan)
    radius = np.full(Phi.shape[1], np.inf)
    beta[valid] = (Z[:, valid].T @ r) / ss[valid]
    radius[valid] = np.sqrt(2.0 * sigma2 * math.log(2.0 * K / alpha)) / np.sqrt(ss[valid])
    return {
        "beta": beta,
        "lo": beta - radius,
        "hi": beta + radius,
        "innovation_var": ss / len(Y),
    }


def environment_gate(results, tolerance=0.20, min_effect=0.30):
    lo = np.stack([r["lo"] for r in results])
    hi = np.stack([r["hi"] for r in results])
    valid = np.all(np.isfinite(lo) & np.isfinite(hi), axis=0)
    upper_range = np.max(hi, axis=0) - np.min(lo, axis=0)
    lower_range = np.max(lo, axis=0) - np.min(hi, axis=0)
    positive = np.min(lo, axis=0) > min_effect
    negative = np.max(hi, axis=0) < -min_effect
    return {
        "stable_positive": valid & positive & (upper_range <= tolerance),
        "stable_negative": valid & negative & (upper_range <= tolerance),
        "unstable": valid & (lower_range > tolerance),
        "range_upper": upper_range,
        "range_lower": lower_range,
        "valid": valid,
    }


def run_exp5_corr_env():
    t0 = time.perf_counter()
    rhos = (0.98, 0.75, 0.45, -0.95)
    disc_envs = [corr_env_dgp(make_rng(26005 + 10 * e), 4096, rhos[e]) for e in range(3)]
    conf_envs = [corr_env_dgp(make_rng(26005 + 100 + 10 * e), 8192, rhos[e]) for e in range(3)]
    dep_env = corr_env_dgp(make_rng(26005 + 200), 16384, rhos[3])
    null_conf_envs = [
        corr_env_dgp(make_rng(26005 + 300 + 10 * e), 8192, rhos[e], null=True) for e in range(3)
    ]

    names = disc_envs[0]["names"]
    max_phantom_err = max(
        d["phantom_identity_error"] for d in disc_envs + conf_envs + [dep_env]
    )

    # Discovery: 4-fold cross-fitting with spline+degree-2 basis per env
    disc_cf = []
    for e in range(3):
        folds = np.arange(4096) % 4
        cf = crossfit_innovations(disc_envs[e]["B"], disc_envs[e]["y"], disc_envs[e]["Phi"], folds)
        disc_cf.append(
            {
                "env": e,
                "B_sq_innov_var": float(cf["innovation_var"][0]),
                "phantom_slope": float(cf["residual_slope"][1]),
                "shortcut_slope": float(cf["residual_slope"][2]),
                "true_triple_slope": float(cf["residual_slope"][3]),
                "nuisance_mse_Y": float(cf["mean_val_mse"][0]),
                "nuisance_mse_true_triple": float(cf["mean_val_mse"][4]),
            }
        )

    # Confirmation: exact finite-sample sub-Gaussian intervals + stability gate
    conf_res = [env_confirmation(conf_envs[e]) for e in range(3)]
    gate = environment_gate(conf_res, tolerance=0.20, min_effect=0.30)

    # Nuisance-product bias diagnostic (Section 4.4) on confirmation split using discovery-fitted spline models
    # Fit spline basis on discovery env 0, evaluate out-of-sample on confirmation env 0
    spec0 = fit_basis_spec(disc_envs[0]["B"], degree=2)
    Ltr0 = transform_basis(disc_envs[0]["B"], spec0)
    Lva0 = transform_basis(conf_envs[0]["B"], spec0)
    coef_y0 = np.linalg.lstsq(Ltr0, disc_envs[0]["y"], rcond=None)[0]
    coef_g0 = np.linalg.lstsq(Ltr0, disc_envs[0]["Phi"][:, 3], rcond=None)[0]
    err_y0 = (conf_envs[0]["y"] - Lva0 @ coef_y0) ** 2
    err_g0 = (conf_envs[0]["Phi"][:, 3] - Lva0 @ coef_g0) ** 2
    # Known DGP irreducible variances: Var(Y|B)=1.0625, Var(G|B)=1.0
    RY_hat, RG_hat = float(np.mean(err_y0)), float(np.mean(err_g0))
    MY, MG = float(np.max(err_y0)), float(np.max(err_g0))
    rad_y = MY * math.sqrt(math.log(2.0 / 0.01) / (2.0 * len(err_y0)))
    rad_g = MG * math.sqrt(math.log(2.0 / 0.01) / (2.0 * len(err_g0)))
    UY = max(0.0, RY_hat + rad_y - 1.0625)
    UG = max(0.0, RG_hat + rad_g - 1.0)
    nuisance_bias_ub = math.sqrt(UY * UG)

    # Train 4 models strictly on pooled development (discovery + confirmation) data
    dev_all = disc_envs + conf_envs
    L_dev = np.vstack([d["lower"] for d in dev_all])
    Phi_dev = np.vstack([d["Phi"] for d in dev_all])
    Y_dev = np.concatenate([d["y"] for d in dev_all])

    L_dep = dep_env["lower"]
    Phi_dep = dep_env["Phi"]
    Y_dep = dep_env["y"]
    mse_dep = lambda pred: float(np.mean((Y_dep - pred) ** 2))

    # 1. Nonlinear baseline L_0
    w_base = np.linalg.lstsq(L_dev, Y_dev, rcond=None)[0]
    R_base = mse_dep(L_dep @ w_base)

    # 2. Naive raw single-feature selector by largest |Corr(Phi_j, Y)| on dev
    Yc = Y_dev - Y_dev.mean()
    Phic = Phi_dev - Phi_dev.mean(axis=0)
    raw_corrs = np.abs(Phic.T @ Yc) / (np.linalg.norm(Phic, axis=0) * np.linalg.norm(Yc))
    raw_idx = int(np.argmax(raw_corrs))
    X_raw_dev = np.column_stack([np.ones(len(Y_dev)), Phi_dev[:, raw_idx]])
    X_raw_dep = np.column_stack([np.ones(len(Y_dep)), Phi_dep[:, raw_idx]])
    w_raw = np.linalg.lstsq(X_raw_dev, Y_dev, rcond=None)[0]
    R_raw = mse_dep(X_raw_dep @ w_raw)

    # 3. Pooled residualized shortcut predictor (L_0 + shortcut)
    X_sc_dev = np.column_stack([L_dev, Phi_dev[:, 2]])
    X_sc_dep = np.column_stack([L_dep, Phi_dep[:, 2]])
    w_sc = np.linalg.lstsq(X_sc_dev, Y_dev, rcond=None)[0]
    R_pooled_sc = mse_dep(X_sc_dep @ w_sc)

    # 4. Invariant predictor (L_0 + candidates passing stable_positive or stable_negative)
    stable_idx = np.flatnonzero(gate["stable_positive"] | gate["stable_negative"])
    X_inv_dev = np.column_stack([L_dev, Phi_dev[:, stable_idx]])
    X_inv_dep = np.column_stack([L_dep, Phi_dep[:, stable_idx]])
    w_inv = np.linalg.lstsq(X_inv_dev, Y_dev, rcond=None)[0]
    R_inv = mse_dep(X_inv_dep @ w_inv)

    # Hard negative control: independent null Y_null = L + 0.25*xi
    null_conf_res = [env_confirmation(null_conf_envs[e]) for e in range(3)]
    null_gate = environment_gate(null_conf_res, tolerance=0.20, min_effect=0.30)
    null_passed = [
        names[i]
        for i in np.flatnonzero(null_gate["stable_positive"] | null_gate["stable_negative"])
    ]

    # Summarize per-candidate confirmation table
    cand_summary = {}
    for j, nm in enumerate(names):
        cand_summary[nm] = {
            "betas": [float(conf_res[e]["beta"][j]) for e in range(3)],
            "los": [float(conf_res[e]["lo"][j]) for e in range(3)],
            "his": [float(conf_res[e]["hi"][j]) for e in range(3)],
            "innov_var_env0": float(conf_res[0]["innovation_var"][j]),
            "stable_positive": bool(gate["stable_positive"][j]),
            "unstable": bool(gate["unstable"][j]),
            "range_upper": float(gate["range_upper"][j]),
            "range_lower": float(gate["range_lower"][j]),
        }

    phantom_contains_zero_all = all(
        conf_res[e]["lo"][1] <= 0.0 <= conf_res[e]["hi"][1] for e in range(3)
    )
    elapsed = time.perf_counter() - t0
    return {
        "elapsed_seconds": round(elapsed, 3),
        "max_phantom_identity_error": max_phantom_err,
        "B_sq_exact_proj_innov_var": float(max(conf_res[e]["innovation_var"][0] for e in range(3))),
        "discovery_crossfit": disc_cf,
        "nuisance_bias_ub_env0": nuisance_bias_ub,
        "stable_selected_names": [names[i] for i in stable_idx],
        "naive_raw_selected": names[raw_idx],
        "phantom_intervals_contain_zero_all_envs": phantom_contains_zero_all,
        "shortcut_unstable": bool(gate["unstable"][2]),
        "shortcut_range_lower": float(gate["range_lower"][2]),
        "deployment_mse": {
            "baseline": R_base,
            "invariant": R_inv,
            "pooled_shortcut": R_pooled_sc,
            "naive_raw": R_raw,
        },
        "null_control_passed": null_passed,
        "candidates": cand_summary,
    }


# ======================================================================
# EXPERIMENT 6: REL-PARENT-06
# ======================================================================
def simpson_audit(group, x, y, tol=1e-12):
    group = np.asarray(group)
    x = np.asarray(x, float)
    y = np.asarray(y, float)
    labels, g = np.unique(group, return_inverse=True)
    n = np.bincount(g).astype(float)
    sx = np.bincount(g, weights=x)
    sy = np.bincount(g, weights=y)
    sxy = np.bincount(g, weights=x * y)
    sxx = np.bincount(g, weights=x * x)
    bind = sxy - sx * sy / n
    within_var = sxx - sx * sx / n
    valid = within_var > tol
    slopes = np.full(len(n), np.nan)
    slopes[valid] = bind[valid] / within_var[valid]
    x0 = x - x.mean()
    y0 = y - y.mean()
    global_slope = float((x0 @ y0) / (x0 @ x0))
    pooled_slope = float(bind.sum() / within_var.sum())
    return {
        "n_groups": int(len(labels)),
        "min_within_slope": float(np.nanmin(slopes)),
        "max_within_slope": float(np.nanmax(slopes)),
        "unique_within_slopes": sorted(set(round(float(s), 6) for s in slopes[valid])),
        "global_slope": global_slope,
        "pooled_within_slope": pooled_slope,
        "all_within_opposite": bool(np.all(slopes[valid] * global_slope < 0)),
    }


def temporal_binding_general(parent, timestamp, a, b):
    parent = np.asarray(parent)
    timestamp = np.asarray(timestamp)
    a = np.asarray(a, float)
    b = np.asarray(b, float)
    labels, g = np.unique(parent, return_inverse=True)
    order = np.lexsort((timestamp, g))
    res = np.zeros(len(labels))
    prev_g = -1
    prev_t = None
    sa = sb = 0.0
    for i in order:
        j = g[i]
        if j != prev_g:
            sa = sb = 0.0
            prev_t = None
            prev_g = j
        if prev_t is not None and timestamp[i] == prev_t:
            raise ValueError("Tied timestamps")
        res[j] += sa * b[i] - sb * a[i]
        sa += a[i]
        sb += b[i]
        prev_t = timestamp[i]
    return labels, res


def relational_dgp(rng, n_parents=8192, id_offset=0):
    assert n_parents % 4 == 0
    n = n_parents
    signs = lambda: rng.choice(np.array([-1, 1], dtype=int), size=n)
    parent_id = id_offset + np.arange(n)
    env = np.repeat([0, 1], n // 2)
    H = np.tile(np.repeat([-1, 1], n // 4), 2)
    R, C, eta = signs(), signs(), signs()
    fillers = rng.integers(1, 5, size=n)
    counts = 4 + fillers
    Y = R + 2 * C + eta

    parent = np.repeat(np.arange(n), counts)
    start = np.cumsum(counts) - counts
    timestamp = np.arange(counts.sum()) - np.repeat(start, counts) + 1
    N = len(parent)
    event_type = np.full(N, 3, dtype=int)
    temporal = timestamp <= 2
    is_A = ((timestamp == 1) & (R[parent] == 1)) | ((timestamp == 2) & (R[parent] == -1))
    event_type[temporal & is_A] = 0
    event_type[temporal & ~is_A] = 1
    numeric = (timestamp == 3) | (timestamp == 4)
    event_type[numeric] = 2

    order_sign = signs()
    u = np.where(timestamp == 3, -1, 1) * order_sign[parent]
    x = np.full(N, np.nan)
    y_num = np.full(N, np.nan)
    x[numeric] = 10 + 2 * H[parent[numeric]] + u[numeric]
    y_num[numeric] = 10 - 2 * H[parent[numeric]] + (2 + C[parent[numeric]]) * u[numeric]

    amount = np.full(N, np.nan)
    fill = event_type == 3
    draw = rng.random(N)
    pos_amt = rng.integers(1, 6, size=N)
    amount[fill & (draw >= 0.25) & (draw < 0.5)] = 0.0
    pos_mask = fill & (draw >= 0.5)
    amount[pos_mask] = pos_amt[pos_mask]

    U, V = signs(), signs()
    Zc = np.where(rng.random(n) < 0.02, -1, 1)
    W = U * V * Zc
    X_unsup = np.column_stack([U, V, W] + [signs() for _ in range(5)])
    perm = rng.permutation(N)
    return {
        "parents": {
            "id": parent_id,
            "env": env,
            "H": H,
            "Y": Y.astype(float),
            "R_truth": R,
            "C_truth": C,
            "eta_truth": eta,
            "X_unsup": X_unsup,
        },
        "children": {
            "parent": parent[perm],
            "timestamp": timestamp[perm],
            "event_type": event_type[perm],
            "x": x[perm],
            "y_num": y_num[perm],
            "amount": amount[perm],
        },
    }


def relational_baseline_and_bindings(parents, children):
    n = len(parents["id"])
    p = children["parent"]
    t = children["timestamp"]
    typ = children["event_type"]
    x = children["x"]
    yn = children["y_num"]
    amt = children["amount"]

    a = typ == 0
    b = typ == 1
    num = typ == 2
    fill = typ == 3

    # Baseline M_0: H, total child count, type counts, x_count/sum, y_count/sum, filler sum, filler NULL count
    tot_cnt = np.bincount(p, minlength=n)
    nA = np.bincount(p[a], minlength=n)
    nB = np.bincount(p[b], minlength=n)
    nN = np.bincount(p[num], minlength=n)
    nF = np.bincount(p[fill], minlength=n)
    sx = np.bincount(p[num], weights=x[num], minlength=n)
    sy = np.bincount(p[num], weights=yn[num], minlength=n)
    fill_null = fill & np.isnan(amt)
    fill_zero = fill & (amt == 0.0)
    fill_nonnull = fill & ~np.isnan(amt)
    n_fnull = np.bincount(p[fill_null], minlength=n)
    n_fzero = np.bincount(p[fill_zero], minlength=n)
    s_famt = np.bincount(p[fill_nonnull], weights=amt[fill_nonnull], minlength=n)

    M0 = np.column_stack([parents["H"], tot_cnt, nA, nB, nN, nF, sx, sy, s_famt, n_fnull])

    # Pre-pooling bindings
    assert np.all((nA == 1) & (nB == 1))
    tA = np.bincount(p[a], weights=t[a], minlength=n)
    tB = np.bincount(p[b], weights=t[b], minlength=n)
    assert np.all(tA != tB)
    R_hat = np.sign(tB - tA).astype(int)

    assert np.all(nN == 2)
    sxy = np.bincount(p[num], weights=x[num] * yn[num], minlength=n)
    bind_num = sxy - sx * sy / nN
    C_hat = np.rint(bind_num / 2.0 - 2.0).astype(int)
    T_hat = R_hat + 2 * C_hat

    return {
        "M0": M0,
        "R": R_hat,
        "C": C_hat,
        "T": T_hat,
        "bind_num": bind_num,
        "filler_null_total": int(n_fnull.sum()),
        "filler_zero_total": int(n_fzero.sum()),
    }


def discover_and_confirm_parity(X_disc, X_conf, env_conf, alpha=0.01):
    triples = list(it.combinations(range(X_disc.shape[1]), 3))
    means = np.array([float(np.mean(np.prod(X_disc[:, t], axis=1))) for t in triples])
    best_i = int(np.argmax(np.abs(means)))
    t_sel = triples[best_i]
    orient = 1 if means[best_i] >= 0 else -1

    parity = orient * np.prod(X_conf[:, t_sel], axis=1)
    n = len(parity)
    v = int(np.sum(parity != 1))
    fam = len(triples)
    upper = 1.0 if v == n else float(stats.beta.ppf(1.0 - alpha / fam, v + 1, n - v))
    p_raw = float(stats.binomtest(n - v, n, p=0.5, alternative="greater").pvalue)
    adj_p = min(1.0, fam * p_raw)

    # Simultaneous 2-environment Clopper-Pearson equivalence intervals (two-sided, alpha/2 per env)
    env_cis = []
    for e in (0, 1):
        pe = parity[env_conf == e]
        ne = len(pe)
        ve = int(np.sum(pe != 1))
        lo_e = 0.0 if ve == 0 else float(stats.beta.ppf(alpha / 4.0, ve, ne - ve + 1))
        hi_e = 1.0 if ve == ne else float(stats.beta.ppf(1.0 - alpha / 4.0, ve + 1, ne - ve))
        env_cis.append({"env": e, "n": ne, "v": ve, "rate": ve / ne, "lo": lo_e, "hi": hi_e})
    env_gap_ub = max(env_cis[0]["hi"] - env_cis[1]["lo"], env_cis[1]["hi"] - env_cis[0]["lo"])
    return {
        "selected_triple": list(t_sel),
        "orientation": orient,
        "discovery_mean": float(means[best_i]),
        "confirmation_mean": float(parity.mean()),
        "violations": v,
        "violation_rate": v / n,
        "violation_upper_99_fwer": upper,
        "adjusted_p": adj_p,
        "env_cis": env_cis,
        "env_gap_upper": float(env_gap_ub),
    }


def run_exp6_rel_parent():
    t0 = time.perf_counter()
    disc = relational_dgp(make_rng(26006), n_parents=8192, id_offset=0)
    conf = relational_dgp(make_rng(26006 + 100), n_parents=8192, id_offset=100000)
    dep = relational_dgp(make_rng(26006 + 200), n_parents=8192, id_offset=200000)

    # 6A. Exact 4-way baseline witness fiber
    # Construct 4 parents with H=1, K=1, filler amount=3.0, and all 4 (R, C) in {-1,1}^2
    w_parents = {
        "id": np.arange(4),
        "H": np.ones(4, dtype=int),
    }
    w_p, w_t, w_typ, w_x, w_yn, w_amt = [], [], [], [], [], []
    w_targets = []
    for idx, (rv, cv) in enumerate(it.product((-1, 1), (-1, 1))):
        w_targets.append(rv + 2 * cv)
        # 5 children: 2 temporal, 2 numeric, 1 filler
        w_p.extend([idx] * 5)
        w_t.extend([1, 2, 3, 4, 5])
        w_typ.extend([0 if rv == 1 else 1, 1 if rv == 1 else 0, 2, 2, 3])
        w_x.extend([np.nan, np.nan, 11.0, 13.0, np.nan])
        w_yn.extend([np.nan, np.nan, 8.0 - (2 + cv), 8.0 + (2 + cv), np.nan])
        w_amt.extend([np.nan, np.nan, np.nan, np.nan, 3.0])
    w_ch = {
        "parent": np.array(w_p),
        "timestamp": np.array(w_t),
        "event_type": np.array(w_typ),
        "x": np.array(w_x),
        "y_num": np.array(w_yn),
        "amount": np.array(w_amt),
    }
    w_res = relational_baseline_and_bindings(w_parents, w_ch)
    witness_n_unique_M0 = int(len(np.unique(w_res["M0"], axis=0)))
    witness_n_unique_T = int(len(np.unique(w_targets)))

    # 6B. Exact reconstruction across all 3 cohorts + fresh permutation invariance + general prefix-sum check
    b_disc = relational_baseline_and_bindings(disc["parents"], disc["children"])
    b_conf = relational_baseline_and_bindings(conf["parents"], conf["children"])
    b_dep = relational_baseline_and_bindings(dep["parents"], dep["children"])

    exact_errors = 0
    for cohort, b_out in ((disc, b_disc), (conf, b_conf), (dep, b_dep)):
        T_true = cohort["parents"]["R_truth"] + 2 * cohort["parents"]["C_truth"]
        exact_errors += int(np.sum(b_out["R"] != cohort["parents"]["R_truth"]))
        exact_errors += int(np.sum(b_out["C"] != cohort["parents"]["C_truth"]))
        exact_errors += int(np.sum(b_out["T"] != T_true))

    # Fresh physical child-row permutation on deployment
    rng_perm = make_rng(26006 + 300)
    perm2 = rng_perm.permutation(len(dep["children"]["parent"]))
    dep_perm_ch = {k: v[perm2] for k, v in dep["children"].items()}
    b_dep_perm = relational_baseline_and_bindings(dep["parents"], dep_perm_ch)
    perm_invariance_ok = bool(
        np.array_equal(b_dep["R"], b_dep_perm["R"])
        and np.array_equal(b_dep["C"], b_dep_perm["C"])
        and np.array_equal(b_dep["T"], b_dep_perm["T"])
    )

    # Cross-check general prefix-sum temporal_binding on first 512 deployment parents
    sub_mask = dep["children"]["parent"] < 512
    _, gen_R = temporal_binding_general(
        dep["children"]["parent"][sub_mask],
        dep["children"]["timestamp"][sub_mask],
        (dep["children"]["event_type"][sub_mask] == 0).astype(float),
        (dep["children"]["event_type"][sub_mask] == 1).astype(float),
    )
    general_temporal_eq = bool(np.array_equal(gen_R.astype(int), b_dep["R"][:512]))

    # 6C. Exact Simpson reversal on deployment numeric children
    num_m = dep["children"]["event_type"] == 2
    simpson = simpson_audit(
        dep["children"]["parent"][num_m],
        dep["children"]["x"][num_m],
        dep["children"]["y_num"][num_m],
    )

    # 6D. Supervised progression (fit on Discovery, evaluate on Deployment) + Y_null = eta control
    def fit_eval(Xtr, ytr, Xte, yte):
        w = np.linalg.lstsq(Xtr, ytr, rcond=None)[0]
        return float(np.mean((yte - Xte @ w) ** 2))

    X_base_tr = np.column_stack([np.ones(8192), b_disc["M0"]])
    X_base_te = np.column_stack([np.ones(8192), b_dep["M0"]])
    y_tr, y_te = disc["parents"]["Y"], dep["parents"]["Y"]
    mse_base = fit_eval(X_base_tr, y_tr, X_base_te, y_te)
    mse_temp = fit_eval(
        np.column_stack([X_base_tr, b_disc["R"]]),
        y_tr,
        np.column_stack([X_base_te, b_dep["R"]]),
        y_te,
    )
    mse_num = fit_eval(
        np.column_stack([X_base_tr, b_disc["C"]]),
        y_tr,
        np.column_stack([X_base_te, b_dep["C"]]),
        y_te,
    )
    mse_both = fit_eval(
        np.column_stack([X_base_tr, b_disc["R"], b_disc["C"]]),
        y_tr,
        np.column_stack([X_base_te, b_dep["R"], b_dep["C"]]),
        y_te,
    )
    oracle_sq_errs = (y_te - b_dep["T"]) ** 2
    oracle_all_one = bool(np.allclose(oracle_sq_errs, 1.0))

    # Supervised null control: Y_null = eta on Confirmation
    eta_conf = conf["parents"]["eta_truth"].astype(float)
    X_base_cf = np.column_stack([np.ones(8192), b_conf["M0"]])
    null_sup_conf = gaussian_joint_confirmation(
        eta_conf,
        np.column_stack([b_conf["R"], b_conf["C"]]),
        X_base_cf,
        sigma=1.0,
        alpha=0.01,
    )

    # 6E. Parent-ID leakage trap + key-salted negative control
    rng_leak = make_rng(26006 + 400)
    p_ch = disc["children"]["parent"]
    eta_disc = disc["parents"]["eta_truth"].astype(float)
    tr_m = rng_leak.random(len(p_ch)) < 0.5
    te_m = ~tr_m
    tr_sums = np.bincount(p_ch[tr_m], weights=eta_disc[p_ch[tr_m]], minlength=8192)
    tr_cnts = np.bincount(p_ch[tr_m], minlength=8192)
    lookup = np.divide(tr_sums, tr_cnts, out=np.zeros(8192), where=tr_cnts > 0)
    row_split_mse = float(np.mean((eta_disc[p_ch[te_m]] - lookup[p_ch[te_m]]) ** 2))
    parent_split_mse = float(np.mean((eta_conf - 0.0) ** 2))
    test_parent_overlap = float(np.mean((tr_cnts > 0)[p_ch[te_m]]))

    # Key-salted sign h_p tested on Confirmation parents
    rng_salt = make_rng(26006 + 500)
    h_salt = rng_salt.choice(np.array([-1, 1], dtype=int), size=8192)
    salt_matches = int(np.sum(h_salt == conf["parents"]["eta_truth"]))
    salt_p = float(stats.binomtest(salt_matches, 8192, p=0.5, alternative="two-sided").pvalue)

    # 6F. Unsupervised cross-column parity discovery + 2 hard negative controls
    unsup_planted = discover_and_confirm_parity(
        disc["parents"]["X_unsup"],
        conf["parents"]["X_unsup"],
        conf["parents"]["env"],
        alpha=0.01,
    )
    # Control 1: independent fair W_null
    rng_unull = make_rng(26006 + 600)
    Xd_n1 = disc["parents"]["X_unsup"].copy()
    Xc_n1 = conf["parents"]["X_unsup"].copy()
    Xd_n1[:, 2] = rng_unull.choice(np.array([-1, 1], dtype=int), size=8192)
    Xc_n1[:, 2] = rng_unull.choice(np.array([-1, 1], dtype=int), size=8192)
    unsup_null_fair = discover_and_confirm_parity(Xd_n1, Xc_n1, conf["parents"]["env"], alpha=0.01)

    # Control 2: within-environment permuted W
    Xd_n2 = disc["parents"]["X_unsup"].copy()
    Xc_n2 = conf["parents"]["X_unsup"].copy()
    for e in (0, 1):
        md = disc["parents"]["env"] == e
        mc = conf["parents"]["env"] == e
        Xd_n2[md, 2] = rng_unull.permutation(Xd_n2[md, 2])
        Xc_n2[mc, 2] = rng_unull.permutation(Xc_n2[mc, 2])
    unsup_null_perm = discover_and_confirm_parity(Xd_n2, Xc_n2, conf["parents"]["env"], alpha=0.01)

    elapsed = time.perf_counter() - t0
    return {
        "elapsed_seconds": round(elapsed, 3),
        "witness_unique_M0": witness_n_unique_M0,
        "witness_unique_T": witness_n_unique_T,
        "exact_reconstruction_errors_24576": exact_errors,
        "permutation_invariance_ok": perm_invariance_ok,
        "general_prefix_sum_eq_512": general_temporal_eq,
        "filler_null_vs_zero_counts_dep": {
            "null_count": b_dep["filler_null_total"],
            "zero_count": b_dep["filler_zero_total"],
        },
        "simpson": simpson,
        "deployment_mse": {
            "baseline": mse_base,
            "temporal": mse_temp,
            "numeric": mse_num,
            "both_fitted": mse_both,
            "oracle_all_sq_err_eq_1": oracle_all_one,
        },
        "supervised_null_eta_significant": null_sup_conf["bonferroni_significant"],
        "leakage": {
            "row_split_mse": row_split_mse,
            "exact_43_1664": 43.0 / 1664.0,
            "parent_split_mse": parent_split_mse,
            "test_parent_overlap": test_parent_overlap,
            "key_salt_matches": salt_matches,
            "key_salt_p_value": salt_p,
        },
        "unsupervised_planted": unsup_planted,
        "unsupervised_null_fair": unsup_null_fair,
        "unsupervised_null_perm": unsup_null_perm,
    }


def main():
    t_all = time.perf_counter()
    env_info = {
        "python": sys.version.split()[0],
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "platform": platform.platform(),
        "threads": {
            "OPENBLAS_NUM_THREADS": os.environ.get("OPENBLAS_NUM_THREADS"),
            "MKL_NUM_THREADS": os.environ.get("MKL_NUM_THREADS"),
            "OMP_NUM_THREADS": os.environ.get("OMP_NUM_THREADS"),
        },
    }
    print("Running Gnomon 6-Experiment Preregistered Lab...", flush=True)
    out = {"environment": env_info, "experiments": {}}

    for key, fn in (
        ("SCHEMA-CYCLE-01", run_exp1_schema_cycle),
        ("INV-MIXTURE-02", run_exp2_inv_mixture),
        ("HINGE-REGIME-03", run_exp3_hinge_regime),
        ("STABLE-CUT-04", run_exp4_stable_cut),
        ("CORR-ENV-05", run_exp5_corr_env),
        ("REL-PARENT-06", run_exp6_rel_parent),
    ):
        print(f"  -> {key} ...", flush=True)
        res = fn()
        out["experiments"][key] = res
        print(f"     done in {res['elapsed_seconds']}s", flush=True)

    out["total_elapsed_seconds"] = round(time.perf_counter() - t_all, 3)
    res_path = BASE / "results.json"
    res_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {res_path} (total {out['total_elapsed_seconds']}s).", flush=True)


if __name__ == "__main__":
    main()
