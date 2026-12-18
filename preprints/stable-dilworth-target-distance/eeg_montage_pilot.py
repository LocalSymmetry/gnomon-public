# eeg_montage_pilot.py
# Real PhysioNet EEGMMIDB 10-Subject (S001-S010, runs R04/R08/R12) Day-1 Feasibility & Montage Audit.
# Pure Python EDF+ parser + NumPy/SciPy; keeps subjects S011-S109 strictly untouched.
import hashlib
import json
import re
import time
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.signal import butter, filtfilt

HERE = Path(__file__).resolve().parent
EEG_DIR = HERE / "data_manifest" / "eegmmidb_dev"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def read_edf_plus(path: Path):
    """Minimal, exact pure-Python EDF+ reader for PhysioNet EEGMMIDB."""
    blob = path.read_bytes()
    num_records = int(blob[236:244].decode("ascii").strip())
    rec_dur = float(blob[244:252].decode("ascii").strip())
    ns = int(blob[252:256].decode("ascii").strip())

    pos = 256

    def read_arr(width):
        nonlocal pos
        vals = [blob[pos + i * width : pos + (i + 1) * width].decode("ascii").strip() for i in range(ns)]
        pos += ns * width
        return vals

    labels = read_arr(16)
    _trans = read_arr(80)
    _pdim = read_arr(8)
    pmin = [float(x) for x in read_arr(8)]
    pmax = [float(x) for x in read_arr(8)]
    dmin = [float(x) for x in read_arr(8)]
    dmax = [float(x) for x in read_arr(8)]
    _prefilt = read_arr(80)
    nsamp = [int(x) for x in read_arr(8)]
    _res = read_arr(32)

    eeg_idx = [i for i, lbl in enumerate(labels) if "Annotation" not in lbl]
    ann_idx = [i for i, lbl in enumerate(labels) if "Annotation" in lbl]
    fs = nsamp[eeg_idx[0]] / rec_dur
    total_samples = num_records * nsamp[eeg_idx[0]]
    signals = np.empty((len(eeg_idx), total_samples), dtype=np.float64)
    scales = np.array([(pmax[i] - pmin[i]) / (dmax[i] - dmin[i]) for i in eeg_idx])
    offsets = np.array([pmin[i] - dmin[i] * scales[k] for k, i in enumerate(eeg_idx)])

    events = []
    rec_bytes = sum(nsamp) * 2
    for r in range(num_records):
        rstart = pos + r * rec_bytes
        cpos = rstart
        eeg_k = 0
        for ch in range(ns):
            n_s = nsamp[ch]
            n_b = n_s * 2
            chunk = blob[cpos : cpos + n_b]
            cpos += n_b
            if ch in ann_idx:
                # Parse EDF+ TAL annotations: +onset\x15dur\x14label\x14\x00
                for item in chunk.split(b"\x00"):
                    if not item:
                        continue
                    parts = item.split(b"\x14")
                    if len(parts) < 2:
                        continue
                    timing = parts[0].decode("ascii", errors="ignore")
                    m = re.match(r"([+-]?\d+(?:\.\d+)?)(?:\x15(\d+(?:\.\d+)?))?", timing)
                    if not m:
                        continue
                    onset = float(m.group(1))
                    dur = float(m.group(2)) if m.group(2) else 0.0
                    for lbl_b in parts[1:]:
                        lbl_s = lbl_b.decode("ascii", errors="ignore").strip()
                        if lbl_s in ("T0", "T1", "T2"):
                            events.append((onset, dur, lbl_s))
            else:
                dig = np.frombuffer(chunk, dtype="<i2").astype(np.float64)
                signals[eeg_k, r * n_s : (r + 1) * n_s] = dig * scales[eeg_k] + offsets[eeg_k]
                eeg_k += 1

    norm_labels = [labels[i].replace(".", "").upper() for i in eeg_idx]
    return signals, norm_labels, fs, events


def build_montages(ch_map):
    """Build 4 equal-16-edge bipolar montages over the 64-channel EEGMMIDB layout."""
    # C3 neighborhood (5 electrodes) & C4 neighborhood (5 electrodes)
    L5 = ["C3", "FC3", "C1", "C5", "CP3"]
    R5 = ["C4", "FC4", "C2", "C6", "CP4"]
    for ch in L5 + R5:
        assert ch in ch_map, f"Missing expected channel {ch}"

    def k5_minus_2(nodes):
        all_e = list(combinations(nodes, 2))
        drop = {(nodes[1], nodes[2]), (nodes[3], nodes[4])}
        return [e for e in all_e if e not in drop]

    # 1. Target-priced 2 x (K5 - 2 disjoint edges) = 16 edges (edge connectivity = 3 each!)
    m_priced = k5_minus_2(L5) + k5_minus_2(R5)

    # 2. Star + partial chain (8 edges per side, 16 total; outer nodes have degree 2!)
    def star_chain(nodes):
        c, n1, n2, n3, n4 = nodes
        return [
            (c, n1), (c, n2), (c, n3), (c, n4),  # star
            (n1, n2), (n2, n3), (n3, n4), (n1, n4),  # 4-cycle ring -> wait: outer deg=3!
        ]

    # Use true conventional star + 4-node open path (4 star + 3 ring + 1 bridge = deg-2 corners!)
    def star_open(nodes):
        c, n1, n2, n3, n4 = nodes
        return [(c, n1), (c, n2), (c, n3), (c, n4), (n1, n2), (n2, n3), (n3, n4), (c, n1)]  # wait no duplicate!

    # Clean conventional 16-edge bipolar: star (4) + 2 peripheral links + 2 flanking longitudinal links per side
    m_star_flank = [
        ("C3", "FC3"), ("C3", "C1"), ("C3", "C5"), ("C3", "CP3"),
        ("FC3", "F3"), ("CP3", "P3"), ("C1", "FC1"), ("C5", "T7"),
        ("C4", "FC4"), ("C4", "C2"), ("C4", "C6"), ("C4", "CP4"),
        ("FC4", "F4"), ("CP4", "P4"), ("C2", "FC2"), ("C6", "T8"),
    ]

    # 3. Standard longitudinal bipolar chains (double-banana style covering C3/C4/F/P, 16 edges)
    m_longitudinal = [
        ("FP1", "F3"), ("F3", "FC3"), ("FC3", "C3"), ("C3", "CP3"), ("CP3", "P3"), ("P3", "O1"),
        ("C5", "C3"), ("C3", "C1"),
        ("FP2", "F4"), ("F4", "FC4"), ("FC4", "C4"), ("C4", "CP4"), ("CP4", "P4"), ("P4", "O2"),
        ("C6", "C4"), ("C4", "C2"),
    ]

    # 4. Uniform global 16-edge spanning pairs across scalp (4 pairs touch C3/C4, rest spread globally)
    m_global = [
        ("C3", "FC3"), ("C3", "CP3"), ("C1", "C5"), ("FC3", "C5"),
        ("C4", "FC4"), ("C4", "CP4"), ("C2", "C6"), ("FC4", "C6"),
        ("FP1", "AF3"), ("FP2", "AF4"), ("F7", "FT7"), ("F8", "FT8"),
        ("P7", "PO7"), ("P8", "PO8"), ("O1", "OZ"), ("O2", "OZ"),
    ]

    def to_incidence(edge_names):
        B = np.zeros((len(edge_names), len(ch_map)))
        for idx, (u, v) in enumerate(edge_names):
            B[idx, ch_map[u]] = 1.0
            B[idx, ch_map[v]] = -1.0
        return B

    montages = {
        "target_priced_k5m2": (m_priced, to_incidence(m_priced)),
        "star_plus_flanks": (m_star_flank, to_incidence(m_star_flank)),
        "longitudinal_chain": (m_longitudinal, to_incidence(m_longitudinal)),
        "uniform_global_16": (m_global, to_incidence(m_global)),
    }
    return montages, L5, R5


def audit_montage_faults(B_inc, ell_L, ell_R, real_X, rng):
    """
    Exhaustively audit 0-, 1-, and 2-edge deletions on real recordings + additive edge noise (sigma=5 uV),
    AND separately audit full-electrode vertex failure negative control!
    """
    n_e, n_ch = B_inc.shape
    y_clean = real_X @ B_inc.T  # (T, 16)
    tL_true = real_X @ ell_L
    tR_true = real_X @ ell_R
    tL_var = float(np.var(tL_true)) + 1e-12
    tR_var = float(np.var(tR_true)) + 1e-12
    sigma_edge = 5.0  # 5 uV additive edge acquisition noise

    out = {}
    for s in [0, 1, 2]:
        n_tot = 0
        n_exact = 0
        max_exact_err = 0.0
        noise_vars = []
        rel_mses_noisy = []
        for D in combinations(range(n_e), s):
            n_tot += 1
            keep = [i for i in range(n_e) if i not in D]
            B_sub = B_inc[keep]
            # Check exact recoverability: ell in row-space(B_sub)
            wL = np.linalg.lstsq(B_sub.T, ell_L, rcond=None)[0]
            wR = np.linalg.lstsq(B_sub.T, ell_R, rcond=None)[0]
            resL = float(np.linalg.norm(B_sub.T @ wL - ell_L))
            resR = float(np.linalg.norm(B_sub.T @ wR - ell_R))
            if resL < 1e-9 and resR < 1e-9:
                n_exact += 1
                errL = float(np.max(np.abs(y_clean[:, keep] @ wL - tL_true)))
                errR = float(np.max(np.abs(y_clean[:, keep] @ wR - tR_true)))
                max_exact_err = max(max_exact_err, errL, errR)
                # Exact analytical noise variance of recovered contrast = sigma^2 * (||wL||^2 + ||wR||^2)/2
                nv = 0.5 * (sigma_edge**2) * (float(wL @ wL) + float(wR @ wR))
                noise_vars.append(nv)
                rel_mses_noisy.append(0.5 * (sigma_edge**2) * (float(wL @ wL) / tL_var + float(wR @ wR) / tR_var))
            else:
                # Best minimum-norm proxy error on real waveform (unrecoverable -> huge structural bias!)
                biasL = float(np.mean((y_clean[:, keep] @ wL - tL_true) ** 2)) / tL_var
                biasR = float(np.mean((y_clean[:, keep] @ wR - tR_true) ** 2)) / tR_var
                rel_mses_noisy.append(0.5 * (biasL + biasR))
        out[f"del_{s}"] = {
            "total_patterns": n_tot,
            "exact_recoverable_count": n_exact,
            "exact_recoverable_frac": float(n_exact / n_tot),
            "max_clean_err_when_recoverable": max_exact_err if n_exact > 0 else None,
            "mean_noise_var_when_recoverable_uV2": float(np.mean(noise_vars)) if noise_vars else None,
            "worst_noise_var_when_recoverable_uV2": float(np.max(noise_vars)) if noise_vars else None,
            "mean_rel_mse_all_patterns": float(np.mean(rel_mses_noisy)),
            "worst_rel_mse_all_patterns": float(np.max(rel_mses_noisy)),
        }

    # Negative Control (Hyper-Skeptic #3): Single full-electrode vertex failure inside C3/C4 10-electrode support!
    support_chs = np.flatnonzero((np.abs(ell_L) > 0) | (np.abs(ell_R) > 0))
    vertex_survive = 0
    for ch in support_chs:
        # Losing electrode ch invalidates EVERY edge incident to ch!
        keep = [i for i in range(n_e) if abs(B_inc[i, ch]) < 1e-12]
        if not keep:
            continue
        B_sub = B_inc[keep]
        wL = np.linalg.lstsq(B_sub.T, ell_L, rcond=None)[0]
        wR = np.linalg.lstsq(B_sub.T, ell_R, rcond=None)[0]
        if np.linalg.norm(B_sub.T @ wL - ell_L) < 1e-9 and np.linalg.norm(B_sub.T @ wR - ell_R) < 1e-9:
            vertex_survive += 1
    out["vertex_failure_neg_ctrl"] = {
        "support_electrodes_tested": int(len(support_chs)),
        "exact_surviving_count": int(vertex_survive),
    }
    return out


def motor_imagery_task_check(subj_runs, ell_L, ell_R, fs):
    """
    Check whether mu/beta (8-30 Hz) log-band-power of real C3/C4 Laplacian contrasts carries
    genuine held-out left-vs-right (T1 vs T2) motor imagery signal (leave-one-run-out CV).
    """
    b_filt, a_filt = butter(4, [8.0 / (0.5 * fs), 30.0 / (0.5 * fs)], btype="band")
    # Build per-run epoch feature lists: features = [logP_L, logP_R, logP_L - logP_R]
    run_feats, run_labels = [], []
    for sig, events in subj_runs:
        cL = filtfilt(b_filt, a_filt, ell_L @ sig)
        cR = filtfilt(b_filt, a_filt, ell_R @ sig)
        X_ep, y_ep = [], []
        for onset, dur, lbl in events:
            if lbl not in ("T1", "T2"):
                continue
            i0 = int(round((onset + 0.5) * fs))
            i1 = int(round((onset + min(dur, 4.0)) * fs))
            if i1 - i0 < int(1.0 * fs) or i1 > sig.shape[1]:
                continue
            pL = float(np.log(np.mean(cL[i0:i1] ** 2) + 1e-12))
            pR = float(np.log(np.mean(cR[i0:i1] ** 2) + 1e-12))
            X_ep.append([pL, pR, pL - pR])
            y_ep.append(0 if lbl == "T1" else 1)
        run_feats.append(np.asarray(X_ep))
        run_labels.append(np.asarray(y_ep))

    # Leave-one-run-out linear Fisher/ridge classifier
    correct, total = 0, 0
    for hold in range(len(run_feats)):
        X_tr = np.vstack([run_feats[i] for i in range(len(run_feats)) if i != hold])
        y_tr = np.concatenate([run_labels[i] for i in range(len(run_labels)) if i != hold])
        X_te = run_feats[hold]
        y_te = run_labels[hold]
        if len(X_te) == 0:
            continue
        mu = X_tr.mean(axis=0)
        sd = X_tr.std(axis=0) + 1e-8
        Xtr_n = (X_tr - mu) / sd
        Xte_n = (X_te - mu) / sd
        # Ridge linear discriminant on {-1, +1}
        y_pm = 2.0 * y_tr - 1.0
        A = np.column_stack([np.ones(len(Xtr_n)), Xtr_n])
        w = np.linalg.solve(A.T @ A + 1.0 * np.eye(A.shape[1]), A.T @ y_pm)
        pred = (np.column_stack([np.ones(len(Xte_n)), Xte_n]) @ w > 0).astype(int)
        correct += int(np.sum(pred == y_te))
        total += int(len(y_te))
    return float(correct / max(total, 1)), total


if __name__ == "__main__":
    t0 = time.perf_counter()
    rng = np.random.default_rng(72001)

    # Load S001R04 first to inspect exact labels and sampling rate
    sig0, labels, fs, ev0 = read_edf_plus(EEG_DIR / "S001R04.edf")
    ch_map = {lbl: i for i, lbl in enumerate(labels)}
    print(f"EEGMMIDB verified: {len(labels)} channels, fs={fs} Hz, S001R04 shape={sig0.shape}, events={len(ev0)}")

    montages, L5, R5 = build_montages(ch_map)
    ell_L = np.zeros(len(labels))
    ell_L[ch_map[L5[0]]] = 1.0
    for ch in L5[1:]:
        ell_L[ch_map[ch]] = -0.25
    ell_R = np.zeros(len(labels))
    ell_R[ch_map[R5[0]]] = 1.0
    for ch in R5[1:]:
        ell_R[ch_map[ch]] = -0.25

    # Concatenate a 2000-sample slice from each of the 10 dev subjects for real-waveform fault audit
    real_slices = []
    subj_accs = {}
    for s_id in range(1, 11):
        subj = f"S{s_id:03d}"
        runs = []
        for run in ["R04", "R08", "R12"]:
            sig, lbls, fs_r, evs = read_edf_plus(EEG_DIR / f"{subj}{run}.edf")
            assert lbls == labels and abs(fs_r - 160.0) < 1e-6
            runs.append((sig, evs))
            if run == "R04":
                real_slices.append(sig[:, :2000].T)
        acc, n_ep = motor_imagery_task_check(runs, ell_L, ell_R, fs)
        subj_accs[subj] = {"loro_acc": round(acc, 4), "n_epochs": n_ep}
        print(f"  {subj}: C3/C4 Laplacian 8-30Hz LORO motor-imagery acc = {acc:.4f} ({n_ep} epochs)")

    real_X = np.vstack(real_slices)  # (20000, 64) real EEG potentials across 10 volunteers!
    print(f"\nReal-waveform fault audit across {real_X.shape[0]} samples (10 dev volunteers):")
    montage_results = {}
    for m_name, (edges, B_inc) in montages.items():
        res = audit_montage_faults(B_inc, ell_L, ell_R, real_X, rng)
        montage_results[m_name] = res
        d0, d1, d2 = res["del_0"], res["del_1"], res["del_2"]
        print(
            f"  {m_name:20s}: 0-del={d0['exact_recoverable_count']}/1 (nv={d0['mean_noise_var_when_recoverable_uV2']}), "
            f"1-del={d1['exact_recoverable_count']:2d}/16 ({d1['exact_recoverable_frac']*100:5.1f}%), "
            f"2-del={d2['exact_recoverable_count']:3d}/120 ({d2['exact_recoverable_frac']*100:5.1f}%, "
            f"mean_rel_mse={d2['mean_rel_mse_all_patterns']:.4f}), "
            f"vertex_ctrl={res['vertex_failure_neg_ctrl']['exact_surviving_count']}/10"
        )

    mean_acc = float(np.mean([v["loro_acc"] for v in subj_accs.values()]))
    med_acc = float(np.median([v["loro_acc"] for v in subj_accs.values()]))
    print(f"\n10-subject dev motor-imagery C3/C4 Laplacian accuracy: mean={mean_acc:.4f}, median={med_acc:.4f}")

    out = {
        "metadata": {
            "dataset": "PhysioNet EEGMMIDB v1.0.0 (Discovery dev subjects S001-S010, runs R04/R08/R12; S011-S109 untouched)",
            "channels": len(labels),
            "fs_hz": fs,
            "elapsed_seconds": round(time.perf_counter() - t0, 2),
            "prereg_sha256": sha256_file(HERE / "PREREGISTRATION_PILOTS.md"),
            "script_sha256": sha256_file(Path(__file__).resolve()),
        },
        "montage_fault_audit": montage_results,
        "subject_task_informativeness": {
            "per_subject": subj_accs,
            "mean_acc": mean_acc,
            "median_acc": med_acc,
        },
    }
    out_path = HERE / "results_eeg_pilot.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED EEG PILOT RESULTS: {out_path}")
