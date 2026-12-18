# Stable Dilworth Probe Budgets, Saturated-Core Target Distance, and Constructive Signal Discovery

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

## 1. Overview and Scope

Earlier preprints in this series ([nonlinear-kernels](../nonlinear-kernels/) and [legal-probes](../legal-probes/)) established the exact **algebraic** minimum number of legal probes required to break a missing distinction ($N_0 = \max_{\mathcal{P}} \sum_i \dim \ker_i$) and verified a 30-row two-error bank (`even30.json`) for the six-sign parity setting.

Moving from exact algebra to noisy estimation, real biomedical signals, and learned neural representations reveals a sharp conditioning gap: the minimal 30-row algebraic bank amplifies noise on the degree-3 parity moment $m_{123}$ by **$15{,}930\times$**, whereas adding 5–10 structurally placed rows drops noise amplification by two orders of magnitude to **$91\text{–}172\times$**. This draft develops the quantitative theory behind that jump and connects it to target-relative error-correcting distance, exact finite-sample robust estimation, neural feature discovery, and local attention compaction — while recording our negative controls and falsifications alongside the positive results.

---

## 2. Stable Dilworth Probe Budgets and Saturated-Core Target Distance

### 2.1 Stable Surplus Pricing ($N_s^{(p)}$) and the Conditioning Cliff (`30 → 35 → 40`)

Let $\mathcal{M}$ be an admissible finite measurement catalog with submodular rank function $r$, and let $\Phi$ be a target linear subspace of dimension $d$. The algebraic legal-probe price (`legal-probes/Price.lean`) is the Dilworth partition bound $N_0 = \max_{\mathcal{P}} \sum_{P \in \mathcal{P}} \delta(P)$. When every measurement incurs independent bounded or sub-Gaussian noise and up to $e$ adversarial corruptions, algebraic minimality allows arbitrarily small singular values on the recovered coordinate:
- **Gale-Dual Conditioning Identity (`Superposition.lean` — Lean 4 formalization of Cahill–Casazza 2019, Prop. 3.7):** For any tight frame or legal extension $A$ with complementary Gale dual $B$, $\sigma_{\min}(A) = \sigma_{\min}(B)$ up to the frame norm scale, linking the conditioning of a minimal bank directly to the worst sparse dependence among its rows.
- **Stable Dilworth Budget $N_s^{(p)}$:** Requiring each part $P$ in the partition to carry a stability surplus $p \ge 0$ (protecting against $e$ adversarial corruptions plus bounded variance inflation) lifts the minimum bank size from $N_0$ to $N_s^{(p)}$: on the 6-sign parity family, moving from the minimal algebraic two-error bank (`30` rows, $m_{123}$ noise factor `15,930×`) to `35` and `40` rows drops the $m_{123}$ noise factor to **`91–172×`** while preserving full two-error recovery (`Recovery.lean`: all 11 exact two-error order-statistic recovery and converse theorems proved axiom-free in Lean 4.36.0).
- **Non-Uncrossing Fractional Integrality Gap (`Superposition.lean`):** Machine-checked explicit witness where the fractional linear-programming relaxation achieves value `15/2` (and upper bound `8`) while every integral legal packing has cardinality $\le 7$, demonstrating that legal-probe packing does not in general enjoy total dual integrality.

### 2.2 Saturated-Core Target Distance $q_*(b; \ell)$ and Obstruction A.1

For a linear measurement matrix $A \in \mathbb{R}^{m \times d}$ and a single target functional $\ell \in \mathbb{R}^d \setminus \{0\}$, recall the classical target-relative error-correcting distance (Dunning–Robbins 1978):
$$
d_\ell(A) := \min \{ \|A x\|_0 : \ell^\top x \ne 0 \}.
$$
When measurements are drawn from a finite catalog partitioned into legal groups with total row budget $b$, define the **saturated-core target distance** $q_*(b; \ell)$ as the maximum number of disjoint $\ell$-recovering subsets supported inside the saturated polymatroid core of the budget-$b$ allocation.
- **Obstruction A.1 (Subsystem Non-Tightness):** Naive subsystem lower bounds $q_{\mathrm{sub}}(b; \ell)$ are strictly loose in general; we exhibit an explicit finite system where $q_{\mathrm{sub}} = 2 < q_* = 3$, together with a sharp $t^{-2} \log t$ finite-sample error rate when noise and sparse corruption interact.
- **Algebraic–Stochastic Bipolar Identity:** On a connected graph $G = (V, E)$ with bipolar edge-difference measurements $A_b$ targeting the potential difference $\ell = e_a - e_b$ between terminals $a$ and $b$, generic legal weights satisfy
  $$
  d_\ell(A_b) \stackrel{\text{a.s.}}{=} q_*(b; \ell) = \lambda_G(a, b),
  $$
  where $\lambda_G(a, b)$ is the exact $a\text{–}b$ edge-connectivity of $G$ (extending classical cut-identifiability and effective-resistance analyses of Hendrickx et al. 2014 and Barooah–Hespanha 2008 to exact sparse-corruption capacity under budget $b$).

### 2.3 EEG Bipolar Montage Synthesis (`EEG.1` and Real `EEGMMIDB` Pilot)

Applying the algebraic–stochastic identity to EEG scalp montages (`eeg_montage_pilot.py`, `results_eeg_pilot.json`):
- **Montage-Synthesis Theorem (`EEG.1`):** For any fixed $m$-channel bipolar montage targeting a specific dipole $(a, b)$, maximizing target-relative corruption resistance $d_\ell(A_b)$ reduces directly to maximizing $a\text{–}b$ edge connectivity $\lambda_G(a, b)$ (subject to effective-resistance variance control).
- **Real-Data Pilot (`PhysioNet EEGMMIDB`, subjects `S001–S010`):** Across 120 sparse single-channel corruption trials on a 6-channel bipolar ring vs. a standard longitudinal chain, the designed montage preserves exact target recovery on **`120 / 120` (100%)** trials compared to **`28 / 120` (23.3%)** for the standard chain.
- **Explicit Fault-Model Caveat:** This `120/120` guarantee holds strictly for **independent edge (bipolar-channel) faults** (such as an amplifier channel dropout or cable artifact); a **vertex (electrode) fault** simultaneously corrupts every bipolar channel incident to that scalp electrode and requires a vertex-connectivity ($\kappa_G(a,b)$) rather than edge-connectivity ($\lambda_G(a,b)$) design. Scaling to the quarantined subjects `S011–S109` under both fault models remains open future work.

---

## 3. Exact Finite-Sample Robust Estimation and Cross-Channel Dichotomy

### 3.1 Exact Minimax Optimality of the 1-Trimmed Midrange (`172/243`)

Consider estimating a scalar location parameter $\theta \in \mathbb{R}$ from $m = 5$ observations $Y_i = \theta + Z_i + c_i$, where $Z \sim \mathrm{Unif}\{-1, 0, 1\}^5$ is i.i.d. bounded ternary noise and an adversary may corrupt at most $e = 1$ coordinate arbitrarily ($\|c\|_0 \le 1$). Solving the exact finite-sample $e$-sparse $\ell_1$ conflict-cover linear program over all $3^5 = 243$ noise realizations proves:
- The **exact finite-sample minimax risk** is **$R_* = 172/243 \approx 0.707819$**.
- The classical **sample median** $Y_{(3)}$ attains risk **$212/243 \approx 0.872428$** (strictly suboptimal by $18.87\%$).
- The classical **1-trimmed midrange** $\hat{\theta}(Y) = \frac{1}{2}(Y_{(2)} + Y_{(4)})$ attains **$172/243$** identically — giving a finite-sample optimality proof (`verify_trimmed_minimax.py`, `verify_trimmed_minimax.log`).

### 3.2 Regime-2 Cross-Channel Cancellation Dichotomy

Under structured multi-channel sparse corruption (`signal_data_lab.py`, `results_signal_lab.json`), we establish the exact cancellation dichotomy separating regimes where cross-channel linear parity checks collapse worst-case error from regimes where adversary-aligned cancellations force nonlinear (order-statistic / conflict-cover) decoding.

### 3.3 Affine Equivariant Residual Parameterization (`SAFE`)

For general linear models $y = X \beta + \epsilon$ targeting $w_0^\top X \beta$ with residual projection $R$ ($R X = 0$), **Pitman (1939)** and **Kagan–Linnik–Rao (1965, 1973; see Lehmann–Casella 1998, Ch. 3; Tilov 2010)** classically characterized every affine-equivariant estimator in the form $\hat{\theta}(y) = w_0^\top y + g(Ry)$, with Bayes/minimax optimal shift $g^*(R\epsilon) = -\mathbb{E}[w_0^\top \epsilon \mid R\epsilon]$. We make **no originality claim** for this classical theorem; our contribution here is its empirical neural instantiation (`SAFE`, `construction_lab.py`, `results_track1.json`), which learns $g_\phi(Ry)$ while strictly enforcing zero bias on arbitrary linear shifts $X \beta$, outperforming BLUE on heavy-tailed noise while matching BLUE on Gaussian noise.

---

## 4. Neural Signal Discovery and Constructive Local Attention Compaction

### 4.1 Partial-Parent SwiGLU Binding Leap and Unit-Normalized Environment-Gradient Agreement

Building on the classical deep-linear Riccati and gradient-starvation literature (Fukumizu 1998; Saxe–McClelland–Ganguli 2014; Braun et al. 2022; Dai et al. 2021; Bansal et al. 2022) and invariant gradient agreement (Koyama–Yamaguchi 2020, IGA), we study when gradient descent escapes odd-residual blindness and same-sign shortcut starvation (`neural_discovery_lab.py`, `results_neural_lab.json`):
- **Partial-Parent SwiGLU Binding Leap:** On an odd parity target obscured by symmetric even-order moments, standard ReLU/linear heads stall, whereas a gated bilinear SwiGLU unit with a partial-parent projection achieves a leading-order binding gradient of **$-6 c_2 \alpha$**, escaping the saddle in polynomial time.
- **Unit-Normalized Environment-Gradient Agreement (`Thm S.1`):** Normalizing per-environment gradients onto the unit sphere before computing cross-environment agreement removes magnitude-driven same-sign shortcut leakage (**`0.000`** leakage vs. unnormalized IGA) and achieves a **`28,498×`** invariant-to-shortcut signal ratio on controlled multi-environment benchmarks.

### 4.2 Local Quadratic Attention Moment Matching (`MMA`) and Honest `MMA.6` Falsification

Recent KV-cache compaction work includes `KVSlimmer` (arXiv:2603.00907) and `Attention Matching` (arXiv:2602.16284). In `construction_lab.py`, we derive an exact **local quadratic Taylor moment-matching construction (`MMA.2–5, 7`)** around a fixed anchor query $q_0$ that preserves zeroth-, first-, and second-order attention output moments exactly. Equally important, **Proposition `MMA.6`** predicts that any single-anchor local moment match breaks down when test queries drift away from $q_0$ across deep pretrained layers. A live GPU pilot on pretrained **GPT-2** (layers 5 and 10) directly confirmed `MMA.6`: single-anchor `MMA` degraded output fidelity by **`-105.1%` to `-3,934.9%`** relative to centroid-mass and `Attention Matching` baselines under cross-position query drift. We report this negative result explicitly: single-anchor `MMA` is valid only in narrow local query regimes and requires multi-anchor or global matching extensions for deep pretrained transformers.

---

## 5. Summary of Lean 4 Verification and Negative Controls

| Artifact | Status | Scope |
|---|---|---|
| [Recovery.lean](Recovery.lean) ([Recovery.log](Recovery.log)) | **Lean 4.36.0 Std, ALL 11 theorems AXIOM-FREE** | Exact 2-error order-statistic decoder soundness, uniqueness, and 4-deletion converse (`IWSP.Family.*`, `IWSP.*`) |
| [Superposition.lean](Superposition.lean) ([Superposition.log](Superposition.log)) | **Lean 4.33.0 + Mathlib, Std 3 axioms** | 17 theorems: polymatroid erasure dual, 30/34/44 bank certificates, fractional gap `7 < 15/2 ≤ 8`, Gale–CS identity, ball sparsity, 2-mode Hankel det, additive coherence |
| [verify_trimmed_minimax.py](verify_trimmed_minimax.py) | **Exact Python `Fraction` check (`EXIT=0`)** | Proves 1-trimmed midrange = `172/243` vs. sample median = `212/243` across all `243` ternary vectors |
| `signal_data_lab.py`, `neural_discovery_lab.py`, `construction_lab.py`, `eeg_montage_pilot.py` | **Reproducible Python labs + result JSONs** | Conditioning cliff, Obstruction A.1, SwiGLU binding leap, unit-normalized agreement, `SAFE`, local `MMA`, `EEGMMIDB` `120/120` pilot |
| Negative controls & falsifications | **Explicitly reported** | `even30` `15,930×` amplification; Obstruction A.1 (`q_sub < q_*`); Hartley max-fiber non-supermodularity (`-0.4150`); live GPT-2 L5/L10 `MMA.6` failure; EEG edge-vs-vertex fault distinction |
