# Stable Dilworth probe budgets, saturated-core target distance, and constructive signal discovery

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

[Full paper](Stable-Dilworth-Target-Distance.md) · [Two-error recovery in Lean 4](Recovery.lean) · [Superposition & Gale-dual theorems in Lean 4](Superposition.lean) · [Trimmed midrange check](verify_trimmed_minimax.py) · [Prior legal probes](../legal-probes/) · [Citation](CITATION.cff)

The minimal 30-row two-error bank in [legal-probes](../legal-probes/) (`even30.json`) is algebraically exact, yet amplifies noise on the degree-3 parity moment $m_{123}$ by $15{,}930\times$. Adding 5–10 structurally placed rows drops that noise factor to $91\text{–}172\times$. This draft develops the quantitative theory connecting stable Dilworth surplus pricing, saturated-core target distance $q_*(b; \ell)$, exact finite-sample robust estimation, neural signal discovery, and local attention compaction — reporting negative controls and falsifications alongside the positive theorems.

## Key results and verification status

| Result | Files | Status |
|---|---|---|
| Exact 2-error order-statistic recovery & 4-deletion converse | [Recovery.lean](Recovery.lean) · [Recovery.log](Recovery.log) | **Lean 4.36.0 Std, ALL 11 theorems axiom-free** (`EXIT=0`) |
| Polymatroid erasure dual, `30/34/44` certs, fractional gap `7 < 15/2 ≤ 8`, Gale–CS identity | [Superposition.lean](Superposition.lean) · [Superposition.log](Superposition.log) | **Lean 4.33.0 + Mathlib**, 17 theorems (`EXIT=0`) |
| Exact finite-sample minimax optimality of 1-trimmed midrange (`172/243` vs median `212/243`) | [verify_trimmed_minimax.py](verify_trimmed_minimax.py) · [verify_trimmed_minimax.log](verify_trimmed_minimax.log) | **Exact `Fraction` check** over all $3^5 = 243$ ternary vectors |
| Stable Dilworth `30→35→40`, Obstruction A.1, Bipolar $d_\ell(A_b) \stackrel{\text{a.s.}}{=} q_*(b;\ell) = \lambda_G(a,b)$ | [signal_data_lab.py](signal_data_lab.py) · [results_signal_lab.json](results_signal_lab.json) | Written proof + reproducible lab |
| EEG bipolar montage (`EEG.1`) & `EEGMMIDB` pilot (`120/120` vs `28/120`, edge faults) | [eeg_montage_pilot.py](eeg_montage_pilot.py) · [results_eeg_pilot.json](results_eeg_pilot.json) | Written theorem + real-data pilot (`S001–S010`; vertex-fault caveat noted) |
| SwiGLU partial-parent binding leap (`-6c_2\alpha`) & unit-normalized gradient agreement (`28,498×`) | [neural_discovery_lab.py](neural_discovery_lab.py) · [results_neural_lab.json](results_neural_lab.json) | Written derivation + reproducible lab |
| `SAFE` neural Pitman estimator & local `MMA.2–5, 7` + live GPT-2 L5/L10 `MMA.6` falsification | [construction_lab.py](construction_lab.py) · [results_track1.json](results_track1.json) | Reproducible lab + honest negative result |
| Target-distance P vs. NP-Hardness dichotomy (`MAX-CUT` reduction), equivariant unification & multi-anchor `MMA` | [Target-Distance-Dichotomy-and-Unification.md](Target-Distance-Dichotomy-and-Unification.md) · [verify_maxcut_hardness.py](verify_maxcut_hardness.py) · [verify_maxcut_hardness.log](verify_maxcut_hardness.log) | **Proved theorems + 17/17 exact finite-field checks** |

## Reproduce

Verify `Recovery.lean` (pure Lean `v4.36.0`, no Mathlib required) and the exact ternary minimax proof:

~~~sh
elan run leanprover/lean4:v4.36.0 lean Recovery.lean
python verify_trimmed_minimax.py
~~~

`Superposition.lean` uses the pinned Mathlib checkout in the sibling [invisible-tensors](../invisible-tensors/lakefile.toml) Lake project (`lake env lean ../stable-dilworth-target-distance/Superposition.lean`). The numerical labs (`signal_data_lab.py`, `neural_discovery_lab.py`, `construction_lab.py`, `eeg_montage_pilot.py`) use Python 3.10+ with NumPy/SciPy (and PyTorch/MNE for the neural and EEG scripts; `signal_data_lab.py` reads `../legal-probes/even30.json` directly).

## Scope and prior work

- **Classical foundations explicitly cited:** Affine-equivariant decomposition $w_0^\top y + g(Ry)$ and optimal shift $g^*(R\epsilon) = -\mathbb{E}[w_0^\top \epsilon \mid R\epsilon]$ are classical results of Pitman (1939) and Kagan–Linnik–Rao (1965, 1973; Lehmann–Casella 1998, Ch. 3; Tilov 2010); we claim only the empirical neural instantiation (`SAFE`). The Gale-dual singular-value identity formalized in `Superposition.lean` is due to Cahill–Casazza (2019, Prop. 3.7). Target-relative distance, graph-cut identifiability, effective resistance, and polymatroid/Dilworth truncations build on Dunning–Robbins (1978), Hendrickx et al. (2014), Barooah–Hespanha (2008), Lovász (1977), Schrijver (2003), and Fujishige (2005). Neural dynamics and KV-cache baselines build on Fukumizu (1998), Saxe et al. (2014), Koyama–Yamaguchi (2020), `KVSlimmer` (arXiv:2603.00907), and `Attention Matching` (arXiv:2602.16284).
- **Open boundaries:** Single-anchor `MMA` fails under cross-position query drift on deep GPT-2 layers (confirming `MMA.6`; see [Target-Distance-Dichotomy-and-Unification.md](Target-Distance-Dichotomy-and-Unification.md) for the multi-anchor nonnegative cross-anchor ridge certificate `MMA-COVER` / `MMA-HYBRID`). The EEG `120/120` guarantee holds for bipolar channel (edge) faults, not scalp-electrode (vertex) faults; scaling to quarantined `EEGMMIDB` subjects `S011–S109` and characterizing tractable subclasses of $q_*(b;\ell)$ beyond graphic bipolar cuts (general $q_*(b;\ell)$ is proved NP-hard via `MAX-CUT` reduction in [Target-Distance-Dichotomy-and-Unification.md](Target-Distance-Dichotomy-and-Unification.md)) remain open.
