# neural_discovery_lab.py
# Preregistered Pure-NumPy/SciPy Neural Signal Discovery Laboratory (Round 2 Upgraded Suite)
# Frozen against PREREGISTRATION.md on untouched seeds 61001-61005.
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
from itertools import product
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import quad
from scipy.special import expit
from scipy.stats import chi2, norm

import gnomon_neural_round1 as R

EPS = 1e-12
START = time.perf_counter()
HERE = Path(__file__).resolve().parent


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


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
# Target A Exact Combinatorial Calculator & KS Utility
# ----------------------------------------------------------------------
def target_exponent(families, counts, ell):
    """
    Exact combinatorial algorithm for small catalogs.
    families[j]: array whose ROWS span W_j.
    counts[j]: surviving number of sampled rows in family j.
    Returns q_star, maximal saturated-core bitmask.
    """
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

    avoid = [
        mask
        for mask in range(size)
        if (mask & ~core) == 0 and not contains[mask]
    ]

    q = 1 + best - max(int(F[mask]) for mask in avoid)
    return int(q), int(core)


def target_exponent_erased(families, counts, ell, s):
    """Enumerate family deletion allocations rather than individual rows."""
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


def ks_statistic(sample, cdf):
    z = np.sort(np.asarray(sample))
    n = len(z)
    F = cdf(z)

    upper = np.arange(1, n + 1) / n
    lower = np.arange(n) / n

    return float(max(np.max(upper - F), np.max(F - lower)))


# ----------------------------------------------------------------------
# Experiment 1 Extension — MULTICUT-DD-01 / Target-Specific Stable Dilworth
# ----------------------------------------------------------------------
def target_cut_extension():
    print("\nMULTICUT-DD-01 / TARGET-SPECIFIC EXTENSION")

    rng = np.random.default_rng(np.random.SeedSequence([61001, 1]))
    n = 40000

    e2 = np.eye(2)
    e3 = np.eye(3)
    e5 = np.eye(5)

    catalog = [
        ("plane-only", [e2, e2[[1]]], [2, 0], e2[0], 1),
        ("orthogonal-helper-1", [e2, e2[[1]]], [2, 1], e2[0], 2),
        ("orthogonal-helper-10", [e2, e2[[1]]], [2, 10], e2[0], 2),
        ("target-line-counterexample", [e2, e2[[0]]], [2, 2], e2[0], 3),
        ("reducible-global-critical", [e5[[0]], e5[1:]], [4, 1], e5[0], 4),
        (
            "parallel-path",
            [
                (e3[0] + e3[1])[None, :],
                e3[[1]],
                (e3[0] + e3[2])[None, :],
                e3[[2]],
            ],
            [1, 1, 1, 1],
            e3[0],
            2,
        ),
    ]

    catalog_results = []
    for name, W, b, ell, expected in catalog:
        q, core = target_exponent(W, b, ell)
        passed = bool(q == expected)
        print(name, "q*=", q, "expected=", expected, "core=", bin(core), "PASS=", passed)
        assert passed
        catalog_results.append(
            {
                "name": name,
                "q_star": q,
                "expected": expected,
                "core_mask": bin(core),
                "pass": passed,
            }
        )

    # Exact distribution: parallel paths (4 * kappa^-2 ~ chi2_2).
    g = rng.normal(size=(n, 4))
    g2 = g * g
    inverse_variance = (
        g2[:, 0] * g2[:, 1] / (g2[:, 0] + g2[:, 1])
        + g2[:, 2] * g2[:, 3] / (g2[:, 2] + g2[:, 3])
    )
    D_parallel = ks_statistic(4 * inverse_variance, lambda z: chi2.cdf(z, 2))

    # Counterexample (Obstruction A.1): plane + TWO target-line rows (kappa^-2 ~ chi2_3).
    A = rng.normal(size=(n, 2, 2))
    x = A[:, :, 0]
    z = A[:, :, 1]
    proj = x - z * (np.sum(x * z, axis=1) / np.sum(z * z, axis=1))[:, None]
    h = rng.normal(size=(n, 2))
    inv_target = np.sum(proj * proj, axis=1) + np.sum(h * h, axis=1)
    D_target = ks_statistic(inv_target, lambda z_: chi2.cdf(z_, 3))

    # Reducible global cut: exact target core has four rows (kappa^-2 ~ chi2_4).
    H = rng.normal(size=(n, 4))
    inv_reducible = np.sum(H * H, axis=1)
    D_reducible = ks_statistic(inv_reducible, lambda z_: chi2.cdf(z_, 4))

    print("parallel-path chi2_2 KS:", D_parallel)
    print("target-line chi2_3 KS:", D_target)
    print("reducible chi2_4 KS:", D_reducible)
    cdf_pass = bool(max(D_parallel, D_target, D_reducible) < 0.015)
    print("target CDF tests PASS:", cdf_pass)

    # Orthogonal-helper representation: D = X + Z/(U+Z) * Y.
    helper_results = []
    for helper in [0, 1, 10]:
        A = rng.normal(size=(n, 2, 2))
        x = A[:, :, 0]
        z = A[:, :, 1]

        U = np.sum(z * z, axis=1)
        dot = np.sum(x * z, axis=1)

        orth = x - z * (dot / U)[:, None]
        X_term = np.sum(orth * orth, axis=1)
        Y_term = dot * dot / U

        if helper == 0:
            Z_term = np.zeros(n)
        else:
            Z_term = rng.chisquare(helper, size=n)

        D_direct = np.sum(x * x, axis=1) - dot * dot / (U + Z_term)
        D_exact = X_term + Z_term / (U + Z_term) * Y_term

        err = float(np.max(np.abs(D_direct - D_exact)))
        print("helper=", helper, "coupling error=", err)
        assert err < 1e-10

        K = 1.0 / np.sqrt(np.maximum(D_exact, 1e-300))
        levels = np.array([0.90, 0.95, 0.975, 0.99, 0.995])
        quantiles = np.quantile(K, levels)
        slope = float(-np.polyfit(np.log(quantiles), np.log(1 - levels), 1)[0])
        print("  finite-tail slope:", round(slope, 4))

        helper_results.append(
            {
                "helper_rows": helper,
                "coupling_max_err": err,
                "descriptive_finite_tail_slope": slope,
                "quantiles": [float(q_) for q_ in quantiles],
            }
        )

    # Target-conditioned deletion price on Obstruction A.1.
    W = [e2, e2[[0]]]
    deletion_price = []
    for s in [0, 1, 2]:
        q, witness = target_exponent_erased(W, [2, 2], e2[0], s)
        print(
            "counterexample deletion budget=",
            s,
            "worst q*=",
            q,
            "deletion allocation=",
            witness,
        )
        deletion_price.append(
            {
                "s": s,
                "worst_q_star": q,
                "deletion_allocation": list(witness),
            }
        )

    return {
        "catalog": catalog_results,
        "cdf_ks": {
            "parallel_path_chi2_2": D_parallel,
            "target_line_chi2_3": D_target,
            "reducible_chi2_4": D_reducible,
            "all_pass_lt_0015": cdf_pass,
        },
        "orthogonal_helper": helper_results,
        "deletion_price_obstruction_A1": deletion_price,
    }


# ----------------------------------------------------------------------
# Experiment 2 Extension — PARITY-DYN-02 / Partial-Anchor Binding Leap
# ----------------------------------------------------------------------
def anchored_swiglu_extension():
    print("\nPARITY-DYN-02 / PARTIAL ANCHOR")

    rng = np.random.default_rng(np.random.SeedSequence([61002, 1]))

    def silu(z):
        return z * expit(z)

    def integrate(f):
        return float(
            quad(
                lambda z: f(z) * norm.pdf(z),
                -12,
                12,
                epsabs=1e-12,
                epsrel=1e-12,
            )[0]
        )

    c2 = integrate(lambda z: (z * z - 1) * silu(z))
    c31 = integrate(lambda z: (z**3 - 3 * z) * z * silu(z))
    D = c31 - 3 * c2

    print("c2=", c2, "c31=", c31, "D=", D)

    alpha = 0.7

    def correlation(t):
        z = np.sin(t)
        h = alpha * z
        return 3 * c2 * alpha * z * z + D * h * z**3

    hfd = 1e-4
    curvature = float(
        -(correlation(hfd) - 2 * correlation(0.0) + correlation(-hfd)) / hfd**2
    )
    expected = float(-6 * c2 * alpha)
    curv_err = float(abs(curvature - expected))

    print("anchored curvature=", curvature, "theory=", expected, "error=", curv_err)
    assert curv_err < 1e-6

    d = 64
    reps = 128

    star = np.zeros(d)
    star[0] = 1.0

    def rows_unit(A):
        return A / np.maximum(np.linalg.norm(A, axis=1, keepdims=True), EPS)

    base = rng.normal(size=(reps, d))
    base[:, 0] = 0
    base = rows_unit(base)

    z0 = 1e-3
    V0 = np.sqrt(1 - z0 * z0) * base + z0 * star

    noise = rng.normal(size=(reps, d))
    noise[:, 0] = 0
    noise = rows_unit(noise)

    U_anchor = 0.7 * star + np.sqrt(1 - 0.7**2) * noise
    U_random = rows_unit(rng.normal(size=(reps, d)))

    def flow(U0, joint):
        U = U0.copy()
        V = V0.copy()

        dt = 0.01
        num = 600
        hit = np.full(reps, np.inf)

        for it in range(num):
            z = V[:, 0]
            a = U[:, 0]
            h = np.sum(U * V, axis=1)

            gv = (
                (6 * c2 * a * z + 3 * D * h * z * z)[:, None] * star
                + (D * z**3)[:, None] * U
            )
            gu = (3 * c2 * z * z)[:, None] * star + (D * z**3)[:, None] * V

            gv -= V * np.sum(gv * V, axis=1, keepdims=True)
            gu -= U * np.sum(gu * U, axis=1, keepdims=True)

            V = rows_unit(V + dt * gv)
            if joint:
                U = rows_unit(U + dt * gu)

            crossed = (V[:, 0] >= 0.1) & ~np.isfinite(hit)
            hit[crossed] = (it + 1) * dt

        return {
            "hit_fraction": float(np.mean(np.isfinite(hit))),
            "median_hit": float(np.median(hit)),
            "median_final_z": float(np.median(V[:, 0])),
            "median_parent_alignment": float(np.median(U[:, 0])),
        }

    anchored = flow(U_anchor, False)
    orthogonal = flow(noise, False)
    random_joint = flow(U_random, True)

    print("partial anchor:", anchored)
    print("orthogonal frozen parent:", orthogonal)
    print("random jointly trained parent:", random_joint)

    emp_pass = bool(
        anchored["hit_fraction"] >= 0.95
        and random_joint["hit_fraction"] <= 0.25
        and orthogonal["hit_fraction"] == 0.0
    )
    print("binding-leap empirical PASS:", emp_pass)

    return {
        "silu_constants": {"c2": c2, "c31": c31, "D_sigma": D},
        "curvature_check": {
            "alpha": alpha,
            "finite_diff": curvature,
            "theory": expected,
            "abs_err": curv_err,
            "leading_hit_time_theory": float(np.log(0.1 / 1e-3) / (6 * c2 * alpha)),
        },
        "partial_anchor": anchored,
        "orthogonal_frozen": orthogonal,
        "random_joint": random_joint,
        "empirical_pass": emp_pass,
    }


# ----------------------------------------------------------------------
# Experiment 3 — SHORTCUT-CAP-03 / Round 2 (3A + 3B + Exact Scalar ODE)
# ----------------------------------------------------------------------
def shortcut_capture_round2():
    print("\nSHORTCUT-CAP-03 / ROUND 2")

    cases = [
        ("3A", (0.999, -0.999), (6144, 192), 0.25),
        ("3B", (0.995, 0.85), (3072, 3072), 0.8 / (0.0725**2)),
    ]

    cases_out = {}

    for case_id, (name, rhos, counts, lam_agree) in enumerate(cases):
        rng = np.random.default_rng(np.random.SeedSequence([61003, case_id]))

        d = 24
        star = R.unit(rng.normal(size=d))

        def draw(n, rho):
            X = rng.normal(size=(n, d))
            B = rng.normal(size=n)
            G = ((X @ star) ** 2 - 1) / np.sqrt(2)

            S = rho * G + np.sqrt(1 - rho * rho) * rng.normal(size=n)
            Y = 1.5 * B + G + 0.05 * rng.normal(size=n)
            return X, B, S, Y, G

        D0 = draw(counts[0], rhos[0])
        D1 = draw(counts[1], rhos[1])

        X, B, S, Y, G = [np.concatenate([D0[j], D1[j]]) for j in range(5)]
        env = np.r_[np.zeros(counts[0], int), np.ones(counts[1], int)]

        baseline = np.column_stack([np.ones(len(Y)), B])
        y, instability = R.cf_residual(baseline, Y, rng)

        # Diagnostic with exact empirical unit shortcut derivative.
        P = S.copy()
        for e in [0, 1]:
            idx = env == e
            P[idx] /= np.mean(S[idx] ** 2)
        P = P[:, None]

        XT, BT, ST, YT, GT = draw(12000, -0.999)
        w0 = 0.04 * R.unit(rng.normal(size=d))

        pooled = np.asarray(counts, dtype=float)
        pooled /= pooled.sum()

        arms = [
            ("pooled", pooled, 0.0),
            ("balanced", np.array([0.5, 0.5]), 0.0),
            ("balanced+agreement", np.array([0.5, 0.5]), lam_agree),
        ]

        print("\n", name)
        print("baseline fold instability:", instability)

        results = {}
        arm_meta = {}

        for arm, weights, lam in arms:
            a = 0.0
            w = w0.copy()

            rbar = float(weights @ np.asarray(rhos))
            variance = float(weights @ (np.asarray(rhos) - rbar) ** 2)
            c = float(lam * variance)
            C_env = float(1 - rbar * rbar + c)

            eta_a = 0.8
            eta_w = 0.10

            ceiling = float(
                min(
                    1.0,
                    2 * (2 - eta_a) / (4 * (1 + c) * (2 - eta_a) + 4 * eta_a * rbar * rbar),
                )
            )

            print(
                " ",
                arm,
                "lambda=",
                round(lam, 5),
                "rho_bar=",
                round(rbar, 6),
                "C_env=",
                round(C_env, 6),
                "population eta_w ceiling=",
                round(ceiling, 5),
            )
            assert eta_w < ceiling

            def objective(a_val, w_val, need_grad=True):
                z = X @ w_val
                pred = a_val * S + (z * z - float(w_val @ w_val)) / np.sqrt(2)

                val, g = R.env_loss(
                    pred - y,
                    env=env,
                    weights=weights,
                    lam=lam,
                    P=P,
                )

                if not need_grad:
                    return val

                ga = float(S @ g)
                gw = np.sqrt(2) * (X.T @ (g * z) - float(np.sum(g)) * w_val)
                return val, ga, gw

            # Separate RNG stream for analytic gradient check (never touches prereg stream!)
            grad_err = None
            if arm == "balanced+agreement":
                gc_rng = np.random.default_rng(np.random.SeedSequence([61003, 99, case_id]))
                a_t = float(gc_rng.normal(scale=0.3))
                w_t = 0.3 * R.unit(gc_rng.normal(size=d))
                _, ga_t, gw_t = objective(a_t, w_t, need_grad=True)
                v_full = R.unit(gc_rng.normal(size=d + 1))
                h_fd = 1e-6
                vp = objective(a_t + h_fd * v_full[0], w_t + h_fd * v_full[1:], need_grad=False)
                vm = objective(a_t - h_fd * v_full[0], w_t - h_fd * v_full[1:], need_grad=False)
                num_d = (vp - vm) / (2 * h_fd)
                ana_d = float(v_full[0] * ga_t + v_full[1:] @ gw_t)
                grad_err = float(abs(num_d - ana_d) / max(1.0, abs(num_d), abs(ana_d)))
                print("  analytic env_loss objective gradcheck:", "%.3e" % grad_err)
                assert grad_err < 1e-6

            history = []
            backtracks = 0
            evaluations = 0
            min_scale = 1.0

            for step in range(80):
                old, ga, gw = objective(a, w)
                evaluations += 1

                descent = float(eta_a * ga * ga + eta_w * float(gw @ gw))

                accepted = False
                scale = 1.0

                if descent < 1e-24:
                    accepted = True

                if not accepted:
                    for _bt in range(30):
                        aa = a - scale * eta_a * ga
                        ww = w - scale * eta_w * gw

                        value = objective(aa, ww, need_grad=False)
                        evaluations += 1

                        if np.isfinite(value) and value <= (
                            old - 1e-4 * scale * descent + 1e-14 * max(1.0, abs(old))
                        ):
                            a, w = aa, ww
                            accepted = True
                            break

                        scale *= 0.5
                        backtracks += 1

                if not accepted:
                    raise RuntimeError("Armijo failure: " + name + " " + arm)

                min_scale = min(min_scale, scale)

                if step in (0, 9, 29, 49, 79):
                    history.append(
                        {
                            "step": step + 1,
                            "a": round(float(a), 4),
                            "norm": round(float(np.linalg.norm(w)), 4),
                            "alignment": round(float(abs(w @ star)), 4),
                            "cos": round(float(abs(R.unit(w) @ star)), 4),
                        }
                    )

            train_pred = a * S + ((X @ w) ** 2 - float(w @ w)) / np.sqrt(2)
            test_pred = a * ST + ((XT @ w) ** 2 - float(w @ w)) / np.sqrt(2)

            out = {
                "train_mse": R.mse(G, train_pred),
                "shift_mse": R.mse(GT, test_pred),
                "cos": float(abs(R.unit(w) @ star)),
                "alignment": float(abs(w @ star)),
                "a": float(a),
                "norm": float(np.linalg.norm(w)),
                "backtracks": int(backtracks),
                "evaluations": int(evaluations),
                "min_step_scale": float(min_scale),
                "trajectory": history,
            }
            results[arm] = out
            arm_meta[arm] = {
                "lambda": float(lam),
                "rho_bar": rbar,
                "variance": variance,
                "C_env": C_env,
                "eta_w_ceiling": ceiling,
                "gradcheck": grad_err,
            }

            print("  trajectory:", history)
            print("  results:", {k: v for k, v in out.items() if k != "trajectory"})

        pool = results["pooled"]
        bal = results["balanced"]
        agr = results["balanced+agreement"]

        if name == "3A":
            passed = bool(
                pool["shift_mse"] > 1.0
                and bal["shift_mse"] < 0.20
                and bal["cos"] > 0.90
                and abs(bal["a"]) < 0.20
            )
            print("3A primary PASS:", passed)
            cases_out[name] = {
                "baseline_instability": instability,
                "arm_meta": arm_meta,
                "arms": results,
                "primary_pass": passed,
            }
        else:
            equality = float(
                max(
                    abs(pool[k] - bal[k])
                    for k in ["a", "cos", "shift_mse", "norm"]
                )
            )
            assert equality < 1e-10
            passed = bool(
                bal["shift_mse"] > 1.0
                and agr["shift_mse"] < 0.35
                and agr["cos"] > 0.90
                and abs(agr["a"]) < 0.25
                and agr["shift_mse"] < 0.25 * bal["shift_mse"]
            )
            print("3B identical-arm error:", equality)
            print("3B primary PASS:", passed)
            cases_out[name] = {
                "baseline_instability": instability,
                "arm_meta": arm_meta,
                "arms": results,
                "identical_arm_error": equality,
                "shift_mse_ratio_agr_over_bal": float(
                    agr["shift_mse"] / max(bal["shift_mse"], EPS)
                ),
                "primary_pass": passed,
            }

    # Scalar shortcut-starvation identity.
    rho = 0.97
    eps = 0.1
    u0 = 1e-4
    errors = []
    dts = (0.004, 0.002, 0.001)

    for dt in dts:
        a_s = 0.0
        u_s = u0
        integral = 0.0

        for _ in range(round(24.0 / dt)):
            da = rho * (1 - u_s) - a_s
            du = 2 * eps * u_s * (1 - u_s - rho * a_s)

            integral += dt * (1 - u_s)
            a_s += dt * da
            u_s += dt * du

        err = float(abs(np.log(u_s / u0) - 2 * eps * ((1 - rho * rho) * integral + rho * a_s)))
        errors.append(err)

    euler_pass = bool(errors[2] < errors[1] < errors[0] and errors[2] < 5e-4)
    print("scalar Euler identity errors:", errors)
    print("Euler refinement PASS:", euler_pass)

    return {
        "cases": cases_out,
        "scalar_ode": {
            "dts": list(dts),
            "errors": errors,
            "refinement_pass": euler_pass,
        },
    }


# ----------------------------------------------------------------------
# Experiment 4 — NEURAL-DISTILL-04 / Round 2 (Empirical Whitening + 4 Arms + Dense)
# ----------------------------------------------------------------------
def empirical_whitener(X):
    """
    Uncentered covariance: the benchmark has known zero input mean.
    All estimates are computed on Discovery only.
    """
    covariance = X.T @ X / len(X)
    vals, vecs = np.linalg.eigh(covariance)

    if vals[0] <= 1e-10 * vals[-1]:
        raise RuntimeError("Empirical whitening failed conditioning audit")

    W = (vecs * (1.0 / np.sqrt(vals))[None, :]) @ vecs.T
    return W, vals


def dense_quadratic_model(X):
    """
    Full-rank trainable two-branch bilinear neural predictor:
      F_M(x) = x^T M x - tr(M).
    Convex in M; tests dense obstruction vs rank-2 distillation.
    """
    d = X.shape[1]

    def model(p, Z=X):
        M = p.reshape(d, d)
        M = 0.5 * (M + M.T)

        f = np.sum((Z @ M) * Z, axis=1) - np.trace(M)

        def backward(g):
            G = Z.T @ (Z * g[:, None]) - g.sum() * np.eye(d)
            return (0.5 * (G + G.T)).ravel()

        return f, backward

    return model


def random_ridge_binding_init(d, rng):
    """Independent continuous random directions; no spectral initialization."""
    w = R.unit(rng.normal(size=d))
    u = R.unit(rng.normal(size=d))
    v = R.unit(rng.normal(size=d))
    return np.concatenate([np.array([0.0, 1.0, 0.3]), w, u, v])


def neural_distill_round2():
    print("\nNEURAL-DISTILL-04 / ROUND 2")

    d = 40
    t_true = 0.4

    rng_teacher = np.random.default_rng(np.random.SeedSequence([61004, 0]))

    Sigma = np.eye(d)
    for j in range(0, d, 2):
        Sigma[j, j + 1] = 0.5
        Sigma[j + 1, j] = 0.5

    # Generator and synthetic evaluation ONLY.
    L = np.linalg.cholesky(Sigma)

    signs = rng_teacher.choice([-1.0, 1.0], size=d)
    wstar = signs / np.sqrt(d)

    alt1 = np.r_[np.ones(10), -np.ones(10)]
    alt2 = alt1.copy()
    rng_teacher.shuffle(alt1)
    rng_teacher.shuffle(alt2)

    ustar = np.zeros(d)
    vstar = np.zeros(d)
    ustar[:20] = signs[:20] * alt1 / np.sqrt(20)
    vstar[20:] = signs[20:] * alt2 / np.sqrt(20)

    teacher = np.column_stack([wstar, ustar, vstar])
    orthonorm_err = float(np.max(np.abs(teacher.T @ teacher - np.eye(3))))
    assert orthonorm_err < 1e-12

    def generate(rng, n, domain, kind, paired=False):
        Z = rng.normal(size=(n, d))
        raw = Z @ L.T

        probs = {
            0: [0.25, 0.50, 0.25],
            1: [0.45, 0.20, 0.35],
            2: [0.10, 0.20, 0.70],
        }[domain]

        if paired:
            B = np.repeat(rng.choice([-1.0, 0.0, 1.0], size=n // 2, p=probs), 2)
        else:
            B = rng.choice([-1.0, 0.0, 1.0], size=n, p=probs)

        if kind == "signal":
            G = 2 * np.maximum(Z @ wstar - t_true, 0) + (Z @ ustar) * (Z @ vstar)
        elif kind == "dense":
            G = (np.sum(Z * Z, axis=1) - d) / np.sqrt(2 * d)
        elif kind == "null":
            G = np.zeros(n)
        else:
            raise ValueError(kind)

        y = 3 * B**2 + G + 0.15 * rng.normal(size=n)
        return raw, B, y, G

    dgps_out = {}

    for kind_id, kind in enumerate(["signal", "null", "dense"]):
        print("\nDGP:", kind)

        def subrng(index):
            return np.random.default_rng(
                np.random.SeedSequence([61004, 1 + kind_id, index])
            )

        rngD = subrng(0)
        rngFit = subrng(1)
        rngRandom = subrng(2)

        D0 = generate(rngD, 4096, 0, kind)
        D1 = generate(rngD, 4096, 1, kind)

        raw, B, y, G = [np.concatenate([D0[j], D1[j]]) for j in range(4)]

        Wwhite, eig = empirical_whitener(raw)
        X = raw @ Wwhite

        whiten_err = float(np.max(np.abs(X.T @ X / len(X) - np.eye(d))))
        print("empirical covariance eigenvalue range:", float(eig[0]), float(eig[-1]))
        print("whitening identity error:", whiten_err)
        assert whiten_err < 1e-10

        env = np.r_[np.zeros(4096, dtype=int), np.ones(4096, dtype=int)]
        goodB = np.column_stack([np.ones(len(B)), B, B * B])
        badB = goodB[:, :2]

        ybad, _ = R.cf_residual(badB, y, rngFit)
        residual, instability = R.cf_residual(goodB, y, rngFit)

        bad_b2_corr = float(np.corrcoef(ybad, B * B)[0, 1])
        aud_b2_corr = float(np.corrcoef(residual, B * B)[0, 1])
        print(
            "bad baseline corr(B^2)=",
            round(bad_b2_corr, 5),
            "audited corr(B^2)=",
            round(aud_b2_corr, 5),
            "fold instability=",
            round(instability, 5),
        )

        predictors = {}
        diagnostics = {}
        gradchecks = {}

        def add_ridge_binding_arm(tag, p0, neural=True):
            model, unpack = R.ridge_binding_model(X)

            if neural:
                theta, loss, nit = R.train(
                    model,
                    p0.copy(),
                    residual,
                    steps=100,
                    ridge=1e-6,
                    env=env,
                    lam=0.10,
                    P=goodB,
                )
                opt_stat = dict(R.train.last_status)
            else:
                theta = p0.copy()
                loss = 0.5 * R.mse(residual, model(theta)[0])
                nit = 0
                opt_stat = None

            c, a, t, w, u, v = unpack(theta)

            latent_map = L.T @ Wwhite
            lw = latent_map @ w
            lu = latent_map @ u
            lv = latent_map @ v

            cos_w = float(abs(R.unit(lw) @ wstar))
            fa = R.factor_alignment(lu, lv, ustar, vstar)
            initial_threshold = float(t / max(float(np.linalg.norm(lw)), EPS))

            def dense_pred(Z, baseline, _theta=theta.copy()):
                return model(_theta, Z)[0]

            predictors[tag + "/network"] = dense_pred

            if not neural:
                diagnostics[tag] = {
                    "cos_w": cos_w,
                    "factor_alignment": fa,
                    "threshold": initial_threshold,
                    "iterations": nit,
                }
                print(tag, diagnostics[tag])
                return

            wn = R.unit(w)
            partial = residual - (X @ u) * (X @ v)
            refined_t, sweep_score = R.exact_hinge_search(X @ wn, partial)

            h = np.maximum(X @ wn - refined_t, 0)
            b = (X @ u) * (X @ v)

            design = np.column_stack([goodB, h, b])
            coeff = R.ols(design, y)

            latent_ridge_norm = float(np.linalg.norm(latent_map @ wn))
            threshold_latent = float(refined_t / max(latent_ridge_norm, EPS))

            def hinge_pred(Z, baseline, _c=float(coeff[-2]), _wn=wn.copy(), _rt=refined_t):
                return _c * np.maximum(Z @ _wn - _rt, 0)

            def binding_pred(Z, baseline, _c=float(coeff[-1]), _u=u.copy(), _v=v.copy()):
                return _c * (Z @ _u) * (Z @ _v)

            def joint_pred(Z, baseline, _hp=hinge_pred, _bp=binding_pred):
                return _hp(Z, baseline) + _bp(Z, baseline)

            predictors[tag + "/hinge"] = hinge_pred
            predictors[tag + "/binding"] = binding_pred
            predictors[tag + "/distilled"] = joint_pred

            diagnostics[tag] = {
                "cos_w": cos_w,
                "factor_alignment": fa,
                "neural_threshold": initial_threshold,
                "refined_threshold": threshold_latent,
                "sweep_score": sweep_score,
                "iterations": nit,
                "optimizer": opt_stat,
            }
            print(tag, diagnostics[tag])

        if kind in ["signal", "null"]:
            ps = R.spectral_initializer(X, residual)
            pr = random_ridge_binding_init(d, rngRandom)
            model0, _ = R.ridge_binding_model(X)

            gc = R.gradcheck(model0, pr, residual, rngFit)
            gradchecks["random_ridge_binding"] = gc
            print("random-init analytic gradient error:", gc)

            add_ridge_binding_arm("spectral-only", ps, neural=False)
            add_ridge_binding_arm("spectral-neural", ps, neural=True)
            add_ridge_binding_arm("random-only", pr, neural=False)
            add_ridge_binding_arm("random-neural", pr, neural=True)

        dense_diag = None
        if kind in ["dense", "null"]:
            dense_model = dense_quadratic_model(X)
            p0 = np.zeros(d * d)

            # Separate RNG check for dense_quadratic_model gradient on dense DGP
            if kind == "dense":
                gc_rng = np.random.default_rng(np.random.SeedSequence([61004, 99]))
                p_gc = gc_rng.normal(scale=0.1, size=d * d)
                gc_dq = R.gradcheck(dense_model, p_gc, residual, gc_rng)
                gradchecks["dense_quadratic"] = gc_dq
                print("dense-Q analytic gradient error:", gc_dq)
                assert gc_dq < 1e-6

            theta, loss, nit = R.train(
                dense_model,
                p0,
                residual,
                steps=45,
                ridge=1e-5,
                env=env,
                lam=0.05,
                P=goodB,
            )
            dq_opt = dict(R.train.last_status)

            M = theta.reshape(d, d)
            M = 0.5 * (M + M.T)

            vals, vecs = np.linalg.eigh(M)
            idx = np.argsort(np.abs(vals))[::-1][:2]
            M2 = (vecs[:, idx] * vals[idx][None, :]) @ vecs[:, idx].T

            def full_quadratic(Z, baseline, _M=M.copy()):
                return np.sum((Z @ _M) * Z, axis=1) - np.trace(_M)

            def low_rank_quadratic(Z, baseline, _M2=M2.copy()):
                return np.sum((Z @ _M2) * Z, axis=1) - np.trace(_M2)

            predictors["dense-Q/full"] = full_quadratic
            predictors["dense-Q/rank2"] = low_rank_quadratic

            rank2_energy = float(np.sum(M2 * M2) / max(float(np.sum(M * M)), EPS))
            dense_diag = {
                "iterations": nit,
                "rank2_energy_fraction": rank2_energy,
                "optimizer": dq_opt,
            }
            print("dense-Q iterations:", nit)
            print("rank-2 retained coefficient energy fraction:", rank2_energy)

        predictors["baseline-trap"] = lambda Z, baseline: baseline**2

        names = list(predictors.keys())
        certs = []
        shift_scores = {}

        for domain in [0, 1, 2]:
            rngC = subrng(10 + domain)
            rngTie = subrng(20 + domain)

            rawT, BT, yT, GT = generate(rngC, 12000, domain, kind, paired=True)
            XT = rawT @ Wwhite

            Ptest = np.column_stack([predictors[name](XT, BT) for name in names])
            certs.append(R.paired_cert(yT, Ptest, rngTie))

            if domain == 2 and kind != "null":
                centered_truth = GT - GT.mean()
                for j, name in enumerate(names):
                    centered_pred = Ptest[:, j] - Ptest[:, j].mean()
                    shift_scores[name] = R.r2(centered_truth, centered_pred)

                print("shift centered clean residual R2:")
                for name in names:
                    print(" ", name, round(shift_scores[name], 5))

        gates = R.four_gates(certs)
        R.print_gates(names, gates)

        gate_map = {name: bool(gates[j].all()) for j, name in enumerate(names)}
        num_conf = int(gates.all(axis=1).sum())
        print("number of all-gate confirmations:", num_conf)

        assert not gate_map["baseline-trap"]

        verdicts = {}
        if kind == "signal":
            for tag in ["spectral-neural", "random-neural"]:
                diag = diagnostics[tag]
                passed = bool(
                    diag["cos_w"] > 0.95
                    and diag["factor_alignment"] > 0.90
                    and abs(diag["refined_threshold"] - t_true) < 0.10
                    and shift_scores[tag + "/distilled"] > 0.85
                    and gate_map[tag + "/network"]
                    and gate_map[tag + "/hinge"]
                    and gate_map[tag + "/binding"]
                    and gate_map[tag + "/distilled"]
                )
                verdicts[tag + "_primary_pass"] = passed
                print(tag, "primary PASS:", passed)

            gain = float(
                shift_scores["random-neural/network"]
                - shift_scores["random-only/network"]
            )
            verdicts["random_init_r2_gain"] = gain
            verdicts["random_init_gain_pass"] = bool(gain > 0.50)
            print("genuine random-init neural R2 gain:", gain)
            print("random-init gain PASS:", gain > 0.50)

        elif kind == "null":
            null_pass = bool(not any(gate_map.values()))
            verdicts["null_control_pass"] = null_pass
            print("null-control PASS:", null_pass)

        elif kind == "dense":
            full = shift_scores["dense-Q/full"]
            low = shift_scores["dense-Q/rank2"]
            dense_pass = bool(
                full > 0.80
                and low < 0.15
                and (full - low) > 0.65
                and gate_map["dense-Q/full"]
            )
            verdicts["dense_obstruction_pass"] = dense_pass
            verdicts["full_minus_low"] = float(full - low)
            print("dense obstruction PASS:", dense_pass)

        dgps_out[kind] = {
            "num_candidates": len(names),
            "candidate_names": names,
            "empirical_cov_eig_min_max": [float(eig[0]), float(eig[-1])],
            "whitening_identity_err": whiten_err,
            "bad_baseline_b2_corr": bad_b2_corr,
            "audited_baseline_b2_corr": aud_b2_corr,
            "fold_instability": instability,
            "gradchecks": gradchecks,
            "diagnostics": diagnostics,
            "dense_diagnostics": dense_diag,
            "shift_centered_r2": shift_scores,
            "gates": {
                name: {
                    "I_IV": [bool(v) for v in row],
                    "all": bool(row.all()),
                }
                for name, row in zip(names, gates)
            },
            "certs": {
                env_label: {
                    name: {
                        "novelty": [float(v) for v in certs[ei][ci, 0]],
                        "concordance": [float(v) for v in certs[ei][ci, 1]],
                        "utility": [float(v) for v in certs[ei][ci, 2]],
                    }
                    for ci, name in enumerate(names)
                }
                for ei, env_label in enumerate(["conf_env0", "conf_env1", "deploy_env2"])
            },
            "num_all_gate_confirmations": num_conf,
            "verdicts": verdicts,
        }

    return {"teacher_orthonorm_err": orthonorm_err, "dgps": dgps_out}


def timed(name, fn):
    t0 = time.perf_counter()
    res = fn()
    dt = float(time.perf_counter() - t0)
    print("\nTIMING", name, round(dt, 3), "seconds")
    return res, dt


if __name__ == "__main__":
    results = {
        "metadata": {
            "timestamp_utc": datetime.now(timezone.utc).isoformat(),
            "python": sys.version,
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "platform": platform.platform(),
            "processor": platform.processor(),
            "blas_threads_env": {
                k: os.environ.get(k)
                for k in (
                    "OPENBLAS_NUM_THREADS",
                    "MKL_NUM_THREADS",
                    "OMP_NUM_THREADS",
                    "NUMEXPR_NUM_THREADS",
                )
            },
            "source_hashes_sha256": {
                "PREREGISTRATION.md": sha256_file(HERE / "PREREGISTRATION.md"),
                "gnomon_neural_round1.py": sha256_file(HERE / "gnomon_neural_round1.py"),
                "neural_discovery_lab.py": sha256_file(HERE / "neural_discovery_lab.py"),
            },
        },
        "timings_seconds": {},
        "warnings": [],
        "experiments": {},
    }

    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")

        r1_base, t1b = timed("MULTICUT-DD-01/base", R.multicutter)
        r1_tgt, t1t = timed("MULTICUT-DD-01/target", target_cut_extension)
        r2_base, t2b = timed("PARITY-DYN-02/base", R.parity_dynamics)
        r2_anc, t2a = timed("PARITY-DYN-02/anchor", anchored_swiglu_extension)
        r3, t3 = timed("SHORTCUT-CAP-03", shortcut_capture_round2)
        r4, t4 = timed("NEURAL-DISTILL-04", neural_distill_round2)
        r5, t5 = timed("REL-NEURAL-05", R.relational_discovery)

        results["warnings"] = [
            {
                "category": w.category.__name__,
                "message": str(w.message),
                "filename": w.filename,
                "lineno": int(w.lineno),
            }
            for w in caught
        ]

    elapsed = float(time.perf_counter() - START)
    results["timings_seconds"] = {
        "MULTICUT-DD-01/base": t1b,
        "MULTICUT-DD-01/target": t1t,
        "PARITY-DYN-02/base": t2b,
        "PARITY-DYN-02/anchor": t2a,
        "SHORTCUT-CAP-03": t3,
        "NEURAL-DISTILL-04": t4,
        "REL-NEURAL-05": t5,
        "total_elapsed_seconds": elapsed,
        "runtime_target_under_45s": bool(elapsed < 45.0),
    }
    results["experiments"] = {
        "MULTICUT-DD-01": {"base": r1_base, "target_extension": r1_tgt},
        "PARITY-DYN-02": {"base": r2_base, "partial_anchor": r2_anc},
        "SHORTCUT-CAP-03": r3,
        "NEURAL-DISTILL-04": r4,
        "REL-NEURAL-05": r5,
    }

    out_path = HERE / "results.json"
    out_path.write_text(
        json.dumps(json_sanitize(results), indent=2, allow_nan=False) + "\n",
        encoding="utf-8",
    )

    print("\nTOTAL ELAPSED SECONDS:", round(elapsed, 3))
    print("RUNTIME TARGET <45s:", elapsed < 45.0)
    print("WARNINGS CAPTURED:", len(results["warnings"]))
    print("RESULTS WRITTEN:", str(out_path))
