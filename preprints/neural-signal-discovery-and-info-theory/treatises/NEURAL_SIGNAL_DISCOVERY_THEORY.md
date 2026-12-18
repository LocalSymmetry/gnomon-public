# Neural Signal Discovery Theory: Why Neural Networks Work and How to Generalize Them to All Data Discovery

- **Authors / Collaboration:** LocalSymmetry / Gnomon & external technical audit (external technical reviewer, high-effort reasoning, two-round derivation + independent audit + preregistered pure-NumPy/SciPy laboratory), directed by the lead researcher (Dr. Local Symmetry).
- **Date:** 2026-12-17
- **Companion Artifacts:** [PREREGISTRATION.md](PREREGISTRATION.md) · [SCORECARD.md](SCORECARD.md) · [results.json](results.json) · [neural_discovery_lab.py](neural_discovery_lab.py) · [gnomon_neural_round1.py](gnomon_neural_round1.py) · [INDEX.md](INDEX.md)
- **Preceding Foundation:** [SIGNAL_THEORY_DATA_MODELING.md](SIGNAL_THEORY_DATA_MODELING.md) (static Gnomon / iWSP signal theory for data modeling).

> **Epistemic Discipline:** Every theorem, check, empirical finding, obstruction, and open conjecture is explicitly tagged:
> `[PROVED THEOREM]` · `[EXACT FINITE CHECK]` · `[PREREGISTERED EMPIRICAL]` · `[OBSTRUCTION]` · `[CONJECTURE]` · `[OPEN]`.

---

## Executive Thesis: Neural Networks as Adaptive Measurement Constructors

Classical signal theory and static Gnomon / iWSP geometry tell us what happens **after** a fixed measurement system $A$ or feature map $M$ is chosen: which target distinctions survive representation (Fiber Geometry), which nonlinear interactions are visible to a fixed probe family (Interaction Geometry), how redundant measurements price inverse conditioning and fault tolerance (Cut Geometry / Stable Dilworth), and how to confirm discoveries without post-selection inflation (Confirmation Geometry).

This monograph answers the deeper dynamical question: **why do neural networks succeed where fixed feature dictionaries fail, where do they provably fail, and how does this unify into a general theory of all data discovery?**

> **Core Thesis:** A neural network is **not** a magic universal black box that overrides information-theoretic or computational limits. It is an **adaptive constructor of signal-relevant measurements**. Its power decomposes into **six coupled geometries** and **three distinct mechanisms** that classical capacity theory conflated:
> 1. **Interaction Accessibility (Creating a Missing Measurement):** Changing activation symmetry, bias shift, or multiplicative gating alters which residual chaos orders have nonzero gradient (e.g., unlocking odd residuals to which unbiased ReLU/SiLU are globally blind).
> 2. **Discovery-Leap Reduction (Making a Weak Measurement Computationally Detectable):** Acquiring an imperfect parent feature with alignment $\alpha > 0$ drops the information exponent of a higher-order interaction—turning an order-3 cubic barrier into quadratic negative curvature $-6 c_2 \alpha$, or a $k$-way interaction into a first-order search of strength $\prod_{j=1}^{k-1} \alpha_j$.
> 3. **Target-Specific Cut Conditioning (Stabilizing Measurement for a Specific Target):** Overparameterization does not help uniformly; target recovery variance $\mathbb{E}[\kappa(A,\ell)^p]$ is governed by the exact **Saturated-Core Target-Specific Critical Exponent** $q_*(b;\ell)$, where even helper rows orthogonal to the target stabilize recovery by resolving contaminating nuisance coordinates.

Conversely, neural networks fail for **equally precise geometric reasons**: early lossy pooling destroys conditional-mean signals irreversibly (`REL-NEURAL-05`), isotropic training concentrates learned rows onto dominant modes and starves weak modes (`Theorem B.2`), high-correlation shortcuts dynamically starve invariant circuits (`Theorem 3.1`), unstructured high-order parities hit exponential CSQ walls (`Theorem 2.8`), and low-rank distillation destroys dense distributed signals (`Theorem 4.3`).

Pairing adaptive neural proposal search with **Discovery-only empirical whitening**, **environment-gradient agreement**, **dual eligibility of undistilled neural and distilled symbolic candidates**, and **independent matched-pair four-gate confirmation** yields the **Neural Signal Discovery Architecture (NSDA)**—verified end-to-end in our preregistered pure-NumPy/SciPy laboratory (`51/51` exact assertions, `46/46` empirical predictions, `0/18` null false confirmations across `666` Clopper–Pearson endpoints, total runtime `3.004 s`).

```mermaid
flowchart TD
    D["Raw Multi-Environment Data (X, B, Y, env)"] --> F["Geometry 1: Fiber & Pre-Pooling Admissibility (E_M <= E_T)"]
    F --> W["Discovery-Only Empirical Whitening & Cross-Fitted Nuisance Removal"]
    W --> P["Geometry 2 & 5: Adaptive Neural Prober + Spectral Witnesses"]
    P --> N["Geometry 4: Environment Reweighting & Normalized Gradient Agreement (C_env)"]
    N --> C["Geometry 3: Target-Specific Cut Conditioning q*(b; l) & Coverage Control"]
    C --> K1["Frozen Undistilled Neural Candidates (Preserves Dense Signals)"]
    C --> K2["Distilled Symbolic / Structural Probes (Hinge Sweep, Low-Rank Factors)"]
    K1 --> G["Geometry 6: Independent Matched-Pair Confirmation (Gates I-III, FWER < 0.05)"]
    K2 --> G
    G --> U["Untouched Shifted Deployment Gate (Gate IV: Practical Utility)"]
```

---

## Part I — The Six Geometries & The Five-Level Discoverability Hierarchy

### 1.1 The Six Coupled Geometries of Neural Discovery

| # | Geometry | Governing Question | Key Mathematical Object | Exact Failure Mode |
|---|---|---|---|---|
| **1** | **Fiber Geometry** | Which distinctions survive representation $M$? | Equivalence partition $E_M \subseteq E_T$ | First-Loss Breakpoint (lossy pooling, Thm 5.2) |
| **2** | **Interaction Geometry** | Which residual orders can probes access? | Chaos / Hermite projection $P_{\mathcal{P}} g$ | Odd-residual gradient blindness (Thm 2.1) |
| **3** | **Cut Geometry** | How stable is target recovery under noise & erasures? | Saturated core $S_*$ & exponent $q_*(b;\ell)$ | Multi-Cut Double Descent / local starvation (Thm 1.1, A.3) |
| **4** | **Nuisance Geometry** | Can invariant mechanisms separate from shortcuts? | Environment score variance $\operatorname{Var}_\omega(g_e)$ | Shortcut starvation & estimation amplification (Thm 3.1, Obstruction S.1) |
| **5** | **Dynamics Geometry** | Does optimization reach the witness in finite time? | Curvature $-6c_2\alpha$, Riccati Gram ODE $\dot C$ | Parity CSQ wall, mode starvation, binding decay (Thm B.2, C.4) |
| **6** | **Confirmation Geometry** | Does the frozen discovery certify out-of-sample? | Clopper–Pearson matched-pair Gates I–IV | Post-selection inflation, dense-distillation loss (Thm 4.3, D.6) |

### 1.2 The Five-Level Universal Discoverability Hierarchy

For any hidden target mechanism $T$ in any domain (tabular, continuous, temporal, relational, or multi-environment), certified discovery requires passing five ordered gates:

- **Level 0 — Admissible Recoverability:** $E_M \subseteq E_T$. The supplied representation must preserve the distinctions that determine $T$. No width, depth, or sample size rescues a violated fiber.
- **Level 1 — Probe Accessibility:** $T \in \overline{\operatorname{span}\,\mathcal{P}}$. The architecture's probe family must have nonzero projection onto $T$'s interaction order.
- **Level 2 — Stable Measurement Geometry:** Target-specific critical exponent $q_{*,s}(b;\ell) > p$ ensures finite $p$-th inverse-conditioning moment even after $s$ adversarial row erasures.
- **Level 3 — Dynamical Accessibility:** Gradient flow or spectral initialization possesses a detectable finite-budget path (nonzero first-order correlation, negative curvature via partial parent alignment, or certified staircase).
- **Level 4 — Invariant Identification & Independent Confirmation:** Environments separate invariant signal from shortcuts ($C_{\mathrm{env}} > 0$ with controlled diagnostic variance), and frozen candidates clear matched-pair Novelty, Concordance, Cross-Environment Stability, and Untouched Deployment Utility gates under a pre-allocated familywise error ledger.

---

## Part II — Multi-Cut Double Descent & The Saturated-Core Target-Specific Stable Dilworth Theorem

### 2.1 Geometry A vs Geometry B and Multi-Cut Double Descent

Classical double descent treats parameter count $p$ and sample count $N$ as scalar global quantities. In real multi-module neural networks, measurements partition into distinct structural families spanning subspaces $W_1, \dots, W_k \subseteq \mathbb{R}^m$.

We explicitly separate two dual regimes (**Round 1 Theorems 1.1–1.5**):
- **Geometry A (Measurement-Space Recovery):** $Z = A x + \xi$ with latent signal $x \in \mathbb{R}^m$, measurement matrix $A \in \mathbb{R}^{n \times m}$, and minimum-norm unbiased recovery of linear functional $\ell^\top x$ with squared noise amplification $\kappa(A, \ell)^2 = \min \{ \|u\|_2^2 : A^\top u = \ell \}$.
- **Geometry B (Sample-Space Ridge / Ridgeless Interpolation):** Design matrix $\Phi \in \mathbb{R}^{N \times p}$ with transpose $A = \Phi^\top$.

#### `[PROVED THEOREM 1.1–1.3]` Orthogonal Multi-Cut Double Descent & Variance Moments
1. For orthogonal Gaussian measurement blocks with private dimensions $c_j$ and row counts $n_j = c_j + r_j$, a target $\ell \in V_j$ with $\|\ell\|_2 = 1$ obeys the exact distributional law
   $$\kappa(A, \ell)^2 \overset{d}{=} \frac{1}{\chi^2_{r_j + 1}},$$
   identically independent of the width $n_{j'}$ of every orthogonal block $j' \neq j$.
2. Its expectation is finite iff $r_j \ge 2$ ($\mathbb{E}[\kappa^2] = 1/(r_j - 1)$), **yet its variance across random designs is finite iff $r_j \ge 4$**. At $r_j = 2$, expected conditional noise MSE is finite (`1.0`), while sample-to-sample variance of that MSE is still infinite.
3. In sample space (Geometry B) with orthogonal Gaussian blocks $(N_j, p_j)$, expected ridgeless prediction variance decomposes additively: $\mathbb{E}[\mathcal{V}] = \sum_j \mathbb{E}[\mathcal{V}_{N_j, p_j}]$. Consequently, a model with $p = 100{,}004$ parameters on $N = 104$ samples ($N_1 = 100, p_1 = 100{,}000$; $N_2 = 4, p_2 = 4$) still has **infinite expected prediction variance** because its local cut $(4, 4)$ sits at the interpolation peak.
4. **Fault-Tolerant Private Width (`Theorem 1.5`):** To retain finite expected squared recovery error after $s$ known row erasures and $b$ unknown adversarial corruptions on private cut $T$, the required width is $n(T) \ge c(T) + s + 2b + 2$.

### 2.2 Why Subsystem Max-Min Fails (`[OBSTRUCTION A.1]`)

For overlapping measurement families $W_1, \dots, W_k \subseteq \mathbb{R}^m$ with Gaussian row counts $b = (b_1, \dots, b_k)$ and nonzero target $\ell \in \mathbb{R}^m$, global Stable Dilworth surplus $q_{\mathrm{global}}$ is too pessimistic whenever an unrelated cut is rank-deficient (`reducible-global-critical`). A natural candidate upgrade is the best complete-subsystem exponent:
$$q_{\mathrm{sub}}(b;\ell) := \max_{S : \ell \in W(S)} \min_{\emptyset \neq T \subseteq S} \bigl[ b(T) - \dim W(T) + 1 \bigr].$$

Round 2 **Theorem A.1** proves $q_{\mathrm{sub}}(b;\ell)$ is a valid **lower bound** on the true tail exponent, but **Obstruction A.1** proves it is **strictly non-tight**:

> **`[OBSTRUCTION A.1]` Target-Line Counterexample:** Take $m = 2$, $W_1 = \mathbb{R}^2$ ($b_1 = 2$), $W_2 = \mathrm{span}(e_1)$ ($b_2 = 2$), and $\ell = e_1$. Checking every subsystem gives $q_{\mathrm{sub}} = \max(1, 2, 1) = 2$. Yet directly computing the Schur complement shows $\kappa(A, e_1)^{-2} = \|P_{z^\perp} x\|_2^2 + \|h\|_2^2 \overset{d}{=} \chi^2_1 + \chi^2_2 = \chi^2_3$, so the **true critical exponent is $3$, not $2$**! The non-target coordinate $e_2$ is resolved inside $W_1$ with 1 residual degree of freedom that adds constructively to the 2 direct rows of $W_2$.

### 2.3 The Exact Solution: The Saturated-Core Target-Specific Stable Dilworth Theorem

Define for every family subset $S \subseteq \{1,\dots,k\}$ the **surplus potential**
$$F_b(S) := b(S) - d(S), \qquad b(S) := \sum_{j \in S} b_j, \qquad d(S) := \dim W(S), \qquad W(S) := \sum_{j \in S} W_j.$$
Because subspace dimension $d(S)$ is submodular ($d(A \cup B) + d(A \cap B) \le d(A) + d(B)$), $F_b(S)$ is **supermodular** ($F_b(A \cup B) + F_b(A \cap B) \ge F_b(A) + F_b(B)$). Therefore its maximizers form a lattice closed under union and intersection, with a unique **inclusion-maximal maximizer**—the **Saturated Core**:
$$F_* := \max_{S \subseteq \{1,\dots,k\}} F_b(S), \qquad S_* := \bigcup \{ S : F_b(S) = F_* \}, \qquad H_* := W(S_*).$$

#### `[PROVED THEOREM A.2]` Saturated-Core Reduction
Almost surely under independent Gaussian rows in each $W_j$:
1. The core rows $A_{S_*}$ span $H_*$.
2. The projections of all exterior rows ($j \notin S_*$) onto $H_*^\perp$ are linearly independent.
3. Consequently, a target $\ell$ is generically recoverable iff $\ell \in H_*$; whenever $\ell \in H_*$, every minimum-norm decoder $u$ satisfies $u_j = 0$ identically for all exterior families $j \notin S_*$, and
   $$\kappa(A, \ell) = \kappa(A_{S_*}, \ell) \qquad \text{almost surely.}$$

#### `[PROVED THEOREM A.3]` Exact Target-Specific Critical Exponent
For every nonzero $\ell \in H_*$, define the **Saturated-Core Target-Specific Critical Exponent**:
$$q_*(b;\ell) := 1 + F_* - \max_{R \subseteq S_* : \ell \notin W(R)} F_b(R) = \min_{T \subseteq S_* : \ell \notin W(S_* \setminus T)} \bigl[ b(T) - d(S_*) + d(S_* \setminus T) + 1 \bigr],$$
and set $q_*(b;\ell) := 0$ if $\ell \notin H_*$. Then there exist positive constants $c, C$ (depending only on the catalog and $b$) and integer $M \ge 0$ such that for all $t \ge 2$,
$$c\, t^{-q_*(b;\ell)} \le \Pr\bigl(\kappa(A,\ell) > t\bigr) \le C\, t^{-q_*(b;\ell)} (1 + \log t)^M.$$
In particular, we obtain the **exact moment equivalence**:
$$\mathbb{E}\bigl[\kappa(A,\ell)^p\bigr] < \infty \iff p < q_*(b;\ell).$$
Across all catalogs, the three exponents obey the strict hierarchy $q_{\mathrm{global}} \le q_{\mathrm{sub}} \le q_*$.

**Three Exact Analytical Corollaries Verified in `MULTICUT-DD-01`:**
1. **Obstruction A.1 ($q_* = 3$ vs $q_{\mathrm{sub}} = 2$):** $\kappa^{-2} \sim \chi^2_3$; verified over $40{,}000$ draws at $\mathrm{KS} = 0.00633$.
2. **Parallel Paths ($q_* = 2$):** Four 1D families $\mathrm{span}(e_1+e_2), \mathrm{span}(e_2), \mathrm{span}(e_1+e_3), \mathrm{span}(e_3)$ with $b = (1,1,1,1)$ yield exact $4\kappa^{-2} \sim \chi^2_2$; verified at $\mathrm{KS} = 0.00257$.
3. **Orthogonal Helper & Logarithmic Correction ($h \ge 1$):** For $W_1 = \mathbb{R}^2$ ($b_1 = 2$), $W_2 = \mathrm{span}(e_2)$ ($b_2 = h$), $\ell = e_1$, adding orthogonal helper rows $e_2 \perp \ell$ stabilizes recovery of $e_1$ via the exact identity
   $$\kappa(A, e_1)^{-2} \overset{d}{=} X + \frac{Z}{U + Z} Y, \qquad X, Y \sim \chi^2_1,\; U \sim \chi^2_2,\; Z \sim \chi^2_h \text{ independent}.$$
   At $h = 0$, $q_* = 1$; for all $h \ge 1$, $q_* = 2$. Crucially, at $h = 1$ the exact tail carries a genuine $t^{-2} \log t$ logarithmic correction—explaining why naive 90%–99.5% log-log quantile slopes measure `1.606` at $h = 1$ while recovering to `1.976` at $h = 10$!

#### `[PROVED THEOREM A.4]` Fault-Tolerant Target-Specific Deletion Price
Under worst-case erasure of up to $s$ rows across families, the surviving critical exponent is
$$q_{*,s}(b;\ell) = \min_{0 \le d \le b,\; \sum_j d_j \le s} q_*(b - d;\ell),$$
where the saturated core $S_*$ **must be recomputed after each deletion allocation**, since erasures can shrink the saturated core discontinuously.

---

## Part III — Adaptive Cut Dynamics: Exact Learned-Cut Evolution

Part II treated the measurement matrix $A$ as fixed. What happens when a neural network **learns** its own measurement rows by gradient flow?

Consider the centered quadratic teacher $Y = (X^\top D X - \operatorname{tr} D)/\sqrt{2}$ with $X \sim \mathcal{N}(0, I_d)$ and symmetric $D \succeq 0$ (eigenvalues $\alpha_1 > \alpha_2 > \dots > \alpha_d \ge 0$), fitted by a single-layer quadratic student $f_W(X) = (X^\top C X - \operatorname{tr} C)/\sqrt{2}$ with learned Gram matrix $C = W^\top W$ ($W \in \mathbb{R}^{r \times d}$) plus optional **coverage regularizer** $\frac{\gamma}{4}\|C - \tau I\|_F^2$.

#### `[PROVED THEOREM B.1]` Exact Riccati Evolution of the Learned Measurement Gram Matrix
Under half-MSE gradient flow on $W$, the learned measurement Gram matrix $C(t) = W(t)^\top W(t)$ obeys the exact matrix Riccati ODE
$$\dot C = A C + C A - 2\beta C^2, \qquad A := D + \gamma\tau I,\qquad \beta := 1 + \gamma.$$
When $C(0) \succ 0$, inverting $P(t) := C(t)^{-1}$ linearizes the flow exactly to $\dot P = -P A - A P + 2\beta I$, yielding the closed-form solution
$$C(t) = \left( e^{-At} C(0)^{-1} e^{-At} + 2\beta \int_0^t e^{-As} e^{-As}\,ds \right)^{-1}.$$

#### `[PROVED THEOREM B.2 & OBSTRUCTION B.1]` Mode Starvation From Isotropic Initialization
Even starting from **perfectly isotropic** initialization $C(0) = c_0 I$ with no coverage penalty ($\gamma = 0$), mode $j$ grows as
$$c_j(t) = \frac{\alpha_j c_0}{c_0 + (\alpha_j - c_0) e^{-2\alpha_j t}}.$$
At the exact time $T_1 = \frac{1}{2\alpha_1} \log\bigl((\alpha_1 - c_0)/c_0\bigr)$ when the dominant mode $\alpha_1$ reaches half-saturation ($c_1(T_1) = \alpha_1/2$), every weaker mode $\alpha_2 < \alpha_1$ is polynomially starved:
$$c_2(T_1) = \Theta\!\left( c_0^{1 - \alpha_2 / \alpha_1} \right) \xrightarrow{c_0 \downarrow 0} 0.$$
Thus **feature learning endogenously manufactures local cut starvation**: wide hidden layers concentrate nearly all effective measurement mass onto dominant modes, proving that nominal hidden width $r$ is **not** independent redundancy across weak signal directions.

#### `[PROVED THEOREM B.3]` Coverage Regularization vs Weight Decay
Adding coverage regularization $\frac{\gamma}{4}\|C - \tau I\|_F^2$ ($\gamma > 0, \tau > 0$) guarantees convergence to
$$C_\infty = \frac{D + \gamma\tau I}{1 + \gamma}, \qquad \lambda_{\min}(C_\infty) \ge \frac{\gamma\tau}{1 + \gamma} > 0,$$
preserving a strict spectral measurement floor in every direction. By contrast, ordinary weight decay $\frac{\lambda}{2}\|W\|_F^2$ shifts each scalar growth rate to $\alpha_j - \lambda$ and **permanently collapses** every weak mode with $\alpha_j \le \lambda$. Weight decay controls parameter norm; coverage regularization controls measurement retention—they are geometrically distinct.

---

## Part IV — Gradient-Flow Parity Barriers & The Partial-Parent Binding Leap

### 4.1 Global Odd-Residual Gradient Blindness

#### `[PROVED THEOREM 2.1]` Global Population Blindness of Unbiased Even-Plus-Linear Activations
Let $X$ have a symmetric distribution ($X \overset{d}{=} -X$) and let $g(X)$ be any odd residual with zero linear projection ($\mathbb{E}[X g(X)] = 0$, e.g., $H_3(w_*^\top X)$ or $(q_1^\top X)(q_2^\top X)(q_3^\top X)$). For any two-layer network using unbiased activations whose nonlinear part is purely even—including unbiased ReLU ($x_+ = \frac{1}{2}x + \frac{1}{2}|x|$), SiLU ($x\sigma(x) = \frac{1}{2}x + x(\sigma(x)-\frac{1}{2})$), GELU, and centered softplus—the population loss decouples identically at **every** parameter vector $\theta$:
$$\mathcal{L}_g(\theta) = \mathcal{L}_0(\theta) + \frac{1}{2}\|g\|_{L^2}^2, \qquad \nabla_\theta \mathbb{E}[f_\theta(X) g(X)] \equiv 0.$$
This is not a local saddle point near initialization; it is global gradient annihilation everywhere in parameter space.

#### `[PROVED THEOREMS 2.2–2.6]` Unlocking Odd Residuals via Shifts and Multiplicative Gates
- **Shifted Hinges (`Theorem 2.2`):** Introducing a nonzero threshold $\tau$ breaks even/odd degeneracy cleanly: $\mathbb{E}[H_3(Z)(Z-\tau)_+] = \tau \varphi(\tau)$, nonzero for all $\tau \neq 0$.
- **SwiGLU Multiplicative Gate (`Theorem 2.4`):** For $B_{u,v}(X) = (u^\top X)\sigma(v^\top X)$ with $\|u\|=\|v\|=1$, $\alpha = u^\top w_*$, $z = v^\top w_*$, $h = u^\top v$, define $c_2 = \mathbb{E}[H_2(Z)\sigma(Z)]$, $c_{31} = \mathbb{E}[H_3(Z) Z \sigma(Z)]$, and $D_\sigma = c_{31} - 3 c_2$ (for SiLU: $c_2 \approx 0.350845$, $c_{31} \approx 0.867330$, $D_\sigma \approx -0.185206$).

### 4.2 Exact Partial-Parent Binding Leap

#### `[PROVED THEOREMS C.1–C.2]` Exact Partial-Parent Correlation & Negative Escape Curvature
For $g(X) = H_3(w_*^\top X)$ and $X \sim \mathcal{N}(0, I_d)$, the SwiGLU signal correlation is exact:
$$\mathcal{C}(u, v) = \mathbb{E}[g(X) B_{u,v}(X)] = 3 c_2 \alpha z^2 + D_\sigma h z^3.$$
Along any unit-speed geodesic $v(t) = v_0 \cos t + w_* \sin t$ starting at $v_0 \perp w_*$, the negative-correlation objective $\mathcal{J} = -\mathcal{C}$ has exact second derivative
$$\left.\frac{d^2}{dt^2} \mathcal{J}(v(t))\right|_{t=0} = -6 c_2 \alpha.$$
Under spherical correlation-gradient flow with parent $u$ anchored at any $\alpha > 0$:
- The **population threshold is $\alpha_{\min} = 0^+$**: even an imperfect parent flips the escape barrier from cubic ($T = \Theta(z_0^{-1})$) to quadratic negative curvature with exponential escape time
  $$T(z_0 \to z_1) = \frac{1}{6 c_2 \alpha} \log\frac{z_1}{z_0} + O(1).$$
- Orthogonal parent contamination $u_\perp \perp w_*$ enters **only** the cubic remainder $D_\sigma h z^3$, leaving leading escape curvature untouched in the isotropic Gaussian model.
- At $\alpha = 0.7$ for SiLU, exact curvature is $-6 c_2 (0.7) \approx -1.473551$ and leading-order hitting time from $z_0 = 10^{-3}$ to $z_1 = 0.1$ is $3.125$; our preregistered $d = 64$ experiment measured curvature `-1.473551` (err `7.50e-9`), `128/128` escapes at median time `3.16`, versus `0/128` escapes for both $\alpha = 0$ and unanchored jointly trained parents!

#### `[PROVED THEOREM C.3]` Finite-Sample & Nuisance Curvature Margin
When residual $R(X) = g(X) + N(X)$ carries nuisance curvature bound $\eta_{\mathrm{nuis}}$ and estimation error $\eta_{\mathrm{samp}}$ (with probability $\ge 1-\delta$), guaranteed sign preservation of the escape curvature requires
$$\alpha > \frac{\eta_{\mathrm{nuis}} + \eta_{\mathrm{samp}}}{6 c_2}.$$

#### `[PROVED THEOREM C.4 & OBSTRUCTION C.1]` Multiplicative Parent-Alignment Attenuation & Staircase Ceiling
For a $k$-way orthonormal product $g(X) = \prod_{j=1}^k (a_j^\top X)$ with $k-1$ previously learned imperfect parents $u_j = \alpha_j a_j + \sqrt{1 - \alpha_j^2}\,n_j$ (mutually orthogonal nuisances), binding $f_v(X) = \bigl(\prod_{j=1}^{k-1} u_j^\top X\bigr)(v^\top X)$ collapses the order-$k$ search to **exact linear gradient flow**:
$$\dot v = \alpha_{\mathrm{eff}} a_k - v, \qquad \alpha_{\mathrm{eff}} := \prod_{j=1}^{k-1} \alpha_j.$$
**Obstruction C.1 (Binding Fidelity Debt):** Although interaction order drops from $k$ to $1$, sample complexity scales as $\alpha_{\mathrm{eff}}^{-2} = \prod_{j=1}^{k-1} \alpha_j^{-2}$—which still grows **exponentially in depth $k$** if parent alignments remain bounded away from $1$. Depth alone is insufficient; a staircase must maintain high binding fidelity at every rung. Meanwhile, without a staircase, unstructured $k$-parity still faces the exact CSQ query lower bound $(M - 1)\tau^2$ (`Theorem 2.8`; for $d=64, k=9, \tau=0.01$, `2,754,058.45` queries, and exact zero correlation for all degree-$\le 3$ probes).

---

## Part V — Shortcut Starvation, Environment-Gradient Agreement & Discrete-Time Stability

### 5.1 Exact Shortcut-Starvation Dynamics

Consider an invariant mechanism $G(X)$ accompanied by a fast-learning shortcut $S$ with environment correlation $\rho_e = \operatorname{Corr}_e(S, G)$ and slow invariant feature-learning rate $\epsilon \ll 1$.

#### `[PROVED THEOREMS 3.1–3.3]` Exact Starvation Law & Environment-Gradient Agreement
1. In the scalar coupled system $f = a S + b c G$ ($u = b c$), gradient flow obeys the exact closed-form invariant identity
   $$\log\frac{u(t)}{u(0)} = 2\epsilon\left[(1 - \rho^2) \int_0^t (1 - u(s))\,ds + \rho a(t)\right],$$
   producing timescale-separated capture $T_q = \Theta\bigl(\log(1/u(0))/(\epsilon(1-\rho^2))\bigr)$ and permanent capture at $|\rho| = 1$.
2. Across environments with weights $\omega_e$, adding the **environment-gradient agreement penalty**
   $$\mathcal{J}(\theta) = \frac{1}{2} \sum_e \omega_e \mathbb{E}_e[r_\theta^2] + \frac{\lambda}{2} \operatorname{Var}_\omega(g_e), \qquad g_e := \frac{1}{n_e} P_e^\top r_e,$$
   replaces the starvation factor $1 - \bar\rho^2$ with the **effective environment acquisition rate**
   $$C_{\mathrm{env}} = 1 - \bar\rho^2 + \lambda \operatorname{Var}_\omega(\rho_e),$$
   and admits an **exact zero-Hessian linear-time upstream residual gradient**:
   $$d_i = \frac{\omega_{e(i)}}{n_{e(i)}} \Bigl[ r_{\theta, i} + \lambda P_i^\top (g_{e(i)} - \bar g) \Bigr].$$

### 5.2 Exact Coupled-Hessian Stability Ceiling & Diagnostic Normalization

#### `[PROVED THEOREM S.1]` Exact Local Discrete-Time Stability Ceiling
For the unknown-direction tied quadratic invariant branch $F_{a,w}(S, X) = a S + ((w^\top X)^2 - \|w\|^2)/\sqrt{2}$ with $c := \lambda \operatorname{Var}_\omega(\rho_e)$, the population Hessian at the invariant optimum $(a = 0, w = w_*)$ decomposes into eigenvalue $2$ on $w_*^\perp$ and the coupled $2 \times 2$ block
$$H_\parallel = \begin{pmatrix} 1 & 2\bar\rho \\ 2\bar\rho & 4 + 4c \end{pmatrix}.$$
Simultaneous updates with step sizes $(\eta_a, \eta_w)$ are locally asymptotically stable iff
$$0 < \eta_a < 2, \qquad 0 < \eta_w < \min\left\{ 1,\; \frac{2(2 - \eta_a)}{4(1 + c)(2 - \eta_a) + 4\eta_a \bar\rho^2} \right\}.$$

#### Unit-Shortcut-Derivative Diagnostic Normalization & Obstruction S.1
Setting the per-environment diagnostic feature to
$$P_i := \frac{S_i}{\widehat{\mathbb{E}}_{e(i)}[S^2]}$$
ensures $\frac{1}{n_e} \sum_{i \in e} P_i S_i = 1$ identically in every environment $e$. Consequently, $\partial \delta_e / \partial a \equiv 0$: the agreement penalty cannot push the shortcut coefficient through finite-sample variance differences in $S_e^2$ and instead channels all inter-environment discrepancy directly into rotating and growing the invariant hidden vector $w$.

> **`[OBSTRUCTION S.1]` Estimation-Noise Amplification:** Because the acceleration coefficient scales with $\lambda \operatorname{Var}_\omega(\rho_e)$, holding $c = \lambda \operatorname{Var}_\omega(\rho_e)$ constant as environment heterogeneity shrinks requires $\lambda \propto 1/\operatorname{Var}_\omega(\rho_e)$, which amplifies finite-sample fourth-moment noise in $\widehat g_e$.

Our preregistered dissociation (`SHORTCUT-CAP-03`) proved both halves cleanly:
- **Subcase 3A (Opposite-sign imbalanced $\rho = \pm 0.999$, $n = 6144, 192$):** Balancing alone zeroes $\bar\rho$ and cuts shift MSE from `3.6795` to `0.00018`—proving imbalanced opposite-sign benchmarks do **not** isolate agreement.
- **Subcase 3B (Same-sign heterogeneous balanced $\rho = +0.995, +0.85$, $n = 3072, 3072$):** Pooled and balanced ERM are bit-for-bit identical (`0.0` difference, both starved at `shift_mse = 3.7704`). Unit-normalized agreement ($\lambda = 152.20$, $\eta_w = 0.10 < 0.2112$) achieves **`shift_mse = 0.000132`** (**$28{,}498\times$ reduction**, `cos = 0.99999`, `|a| = 0.0050`) with **zero Armijo backtracks and identical 160 evaluations**.

---

## Part VI — End-to-End Certified Discovery Power, NSDA & Universal Obstructions

### 6.1 Zero Post-Selection Penalty for Adaptive Neural Proposal Search

#### `[PROVED THEOREM 4.4]` Separation of Proposal Complexity and Confirmation Multiplicity
Any arbitrary nonconvex neural optimization, spectral search, ablation, or symbolic distillation executed strictly inside the Discovery split incurs **zero** post-selection penalty on an independent Confirmation split. Familywise error depends **only** on the number $Q$ of frozen candidate predictors submitted to Confirmation (e.g., `37` candidates $\times 3$ environments $\times 3$ metrics $\times 2$ endpoints $= 666$ Clopper–Pearson bounds at tail $5\times 10^{-5} \implies \text{FWER} \le 0.0333 < 0.05$).

### 6.2 Non-Asymptotic End-to-End Certified Discovery Power

In the continuous multi-environment Gaussian mechanism model $X = L Z$ ($Z \sim \mathcal{N}(0, I_d)$, $L$ unknown invertible), discrete baseline $B$, and response
$$Y = f_0(B) + a\bigl[(w^\top Z - t_*)_+ - \mu_*\bigr] + b (u^\top Z)(v^\top Z) + \sigma \xi,$$
Round 2 **Theorems D.1–D.6** prove a complete, non-asymptotic power guarantee (not merely false-positive control) for the full Discovery $\to$ Distillation $\to$ Confirmation route without knowing the population covariance $\Sigma = L L^\top$:

1. **`[PROVED THEOREM D.1]` Empirical Whitening Perturbation:** Letting $\widehat W = \widehat\Sigma^{-1/2}$ on Discovery only and $A = \widehat W L$, $S_Z = \frac{1}{N} \sum Z_i Z_i^\top$, we have exact $A^\top A = S_Z^{-1}$. Whenever $\|S_Z - I\|_{\mathrm{op}} \le e < 1$, polar decomposition yields an orthogonal matrix $Q$ with $\|A - Q\|_{\mathrm{op}} \le (1-e)^{-1/2} - 1$—**completely independent of the condition number of $\Sigma$** in latent coordinates.
2. **`[PROVED THEOREMS D.2–D.3]` Explicit Truncated-Matrix-Bernstein Spectral Recovery:** Avoiding invalid sub-Gaussian assumptions on degree-4 Gaussian polynomials, explicit truncation yields operator-norm recovery bounds $E_1, E_2$ for $\widehat m = \frac{1}{N}\sum \widetilde Z_i \widehat R_i$ and deflated $\widehat B = P_{\widehat w^\perp} \widehat M P_{\widehat w^\perp}$, giving exact direction recovery $\|\widehat w - Q w\| \le 2 E_1 / A_1$ and bilinear eigenvector recovery $e_\pm = 2\sqrt{2} E_B / b$.
3. **`[PROVED THEOREM D.4]` Exact Conditional Hinge Refinement & Latent-Standardized Breakpoint Recovery:** On an independent refinement split $D_R$, exact one-dimensional breakpoint search (`exact_hinge_search`) transfers joint centered prediction error to $\Delta_{\mathrm{pred}}$ and controls breakpoint recovery in **latent-standardized units** $\widehat t / \|L^\top \widehat W \widehat w_n\| \to t_*$.
4. **`[PROVED THEOREMS D.5–D.6]` Matched-Pair Power Transfer & End-to-End Four-Gate Recovery:** On matched-baseline pairs ($B_1 = B_2$), $f_0(B)$ cancels identically. Ideal concordance $p_{\mathrm{con}}^* = \mathbb{E}\Phi(|D|/(\sqrt{2}\sigma))$ and utility $p_{\mathrm{util}}^* = \mathbb{E}\Phi(|D|/(2\sqrt{2}\sigma))$ transfer cleanly under centered $L^2$ error $\delta_F \le \Delta_{\mathrm{pred}}$, yielding
   $$\Pr(\text{passes all four operational gates}) \ge 1 - \delta_{\mathrm{proposal}} - \delta_{\mathrm{distillation}} - \delta_{\mathrm{nuisance}} - \delta_{\mathrm{confirmation}}.$$

> **`[OBSTRUCTION D.1]` Conservatism vs Laboratory Reality & `[CONJECTURE D.1]`:** The explicit fourth-moment bounds in Theorems D.2–D.6 are intentionally conservative and can be vacuous at laboratory sample sizes ($d = 40, N = 8192$). Empirically in `NEURAL-DISTILL-04`, Discovery-only empirical whitening + neural refinement achieved `cos_w = 0.99993`, `fa_uv = 0.99994`, threshold error `0.0024`, and shifted clean `R^2 = 0.99977` from **both** spectral initialization (`20` steps) and **pure random initialization** (`37` steps, `+1.7160` gain over random-only)—evidence of adaptive witness construction on this Ridge–Binding mechanism (`Conjecture D.1`), not proof of global nonconvex convergence on arbitrary parity targets.

### 6.3 Two Fundamental Structural Obstructions That Define NSDA's Design

#### `[PROVED THEOREM 4.3]` Dense-Signal Distillation Floor (Why Undistilled Neural Candidates Stay Eligible)
For any centered Gaussian quadratic form $Q_M(Z) = Z^\top M Z - \operatorname{tr} M$ and any symmetric approximation $\widehat M$, $\mathbb{E}[(Q_M - Q_{\widehat M})^2] = 2\|M - \widehat M\|_F^2$. For the dense isotropic signal $Y_{\mathrm{dense}} = 3B^2 + (\|Z\|^2 - d)/\sqrt{2d} + 0.15\xi$, **every** rank-$r$ distillation loses at least $1 - r/d$ of clean signal variance ($R^2_{\mathrm{rank\,2}} \le 2/40 = 0.05$). In `NEURAL-DISTILL-04`, `dense-Q/full` certified all 4 gates at `R^2 = 0.99741`, while `dense-Q/rank2` collapsed to `R^2 = 0.04783`—passing Gates I–III (because 4.8% real signal is statistically detectable!) before **Gate IV (Untouched Deployment Utility)** vetoed it (`LCB = 0.4950 < 0.50`). **Never force distillation as a mandatory gate before confirmation; keep undistilled neural candidates eligible alongside symbolic probes.**

#### `[PROVED THEOREM 5.2]` First-Loss Relational Post-Pooling Impossibility
For variable-length event tables $Z \in \mathbb{R}^{L \times d}$ ($z_i \sim \mathcal{N}(0, I_d)$) with centered Frobenius-orthonormal same-event and directed lag operators $K_0, \dots, K_3$ ($K_h \mathbf{1} = 0, \mathbf{1}^\top K_h = 0$) and response
$$Y = u_*^\top F_0(Z) v_* + q_*^\top \bigl(\cos(0.63) F_2(Z) + \sin(0.63) F_3(Z)\bigr) k_* + 0.10\varepsilon,$$
the Gaussian independence of sample mean $\bar z$ and centered matrix $H_L Z$ enforces $\mathbb{E}[Y \mid L, \bar z] \equiv 0$ identically, imposing the exact floor
$$\mathbb{E}\bigl[(Y - f(L, \bar z))^2\bigr] = 2.01 + \mathbb{E}[f(L, \bar z)^2] \ge 2.01$$
on **every** square-integrable post-pooling predictor regardless of width or depth. In `REL-NEURAL-05`, the post-pooling SiLU MLP was trapped at `MSE = 2.04254` (0 gates), whereas the pre-pooling low-rank bilinear prober generalized across untouched event-length shift ($L \in \{5,6\} \to \{8,9\}$) at `clean MSE = 0.00019` (`0.00005` after distillation), certifying all 4 attribution/temporal/joint candidates while passing `0/5` under Null.

### 6.4 `[CONJECTURE]` The Candidate Acquisition-Rate Law

Synthesizing Parts III–V reveals a common multiplicative structure across our exact dynamical models:
$$\Gamma_{\mathrm{acquisition}} \approx \underbrace{\Gamma_{\mathrm{parent}}}_{\text{binding fidelity}} \cdot \underbrace{\Gamma_{\mathrm{residual}}}_{\text{unexplained invariant evidence}} \cdot \underbrace{\Gamma_{\mathrm{optimization}}}_{\text{local feature-learning geometry}},$$
instantiated exactly by $\Gamma_{\mathrm{parent}} = 6 c_2 \alpha$ (partial-anchor $H_3$) or $\prod_j \alpha_j$ ($k$-way binding), $\Gamma_{\mathrm{residual}} = 1 - \bar\rho^2 + \lambda \operatorname{Var}_\omega(\rho_e)$ (shortcut-environment dynamics), and $2\alpha_j$ (Riccati quadratic mode growth). Determining when these three factors separate—or couple nonlinearly—in general deep architectures remains an open research program.

---

## Part VII — The Final Hyper-Skeptic Boundary

A credible scientific theory is defined as much by what it **refuses** to claim as by what it proves. Across Round 1, Round 2, and our preregistered laboratory, we explicitly **refuse** to promote the following four claims:

1. **⛔ "Overparameterization automatically produces benign generalization."**
   *False.* Without target-relevant saturated-core surplus $q_*(b;\ell)$, coverage control against mode starvation (`Theorem B.2`), and nuisance/shortcut exclusion (`Obstruction F`), adding parameters can leave target variance infinite or worsen shift risk.
2. **⛔ "Depth turns arbitrary parity into polynomial-time gradient discovery."**
   *False.* Depth reduces the discovery leap **only** when intermediate parent witnesses exist and are acquired with sufficient binding fidelity (`Theorem C.4`, `Obstruction C.1`). The unstructured CSQ lower bound (`Theorem 2.8`) remains unbroken.
3. **⛔ "Environment-gradient agreement identifies the invariant mechanism universally."**
   *False.* Identification requires genuinely heterogeneous informative environments, a restricted model class, diagnostic normalization, and bounded estimation noise (`Obstruction S.1`).
4. **⛔ "Successful neural distillation proves the true physical/causal mechanism has been recovered."**
   *False.* Independent four-gate confirmation certifies statistical novelty, directional concordance, cross-environment stability, and shifted predictive utility of a frozen candidate. Observational equivalence (`Obstruction G`) means mechanistic/causal identification still requires structural assumptions or physical interventions.

---

## Part VIII — Preregistered Laboratory Summary & Universal Data-Discovery Playbook

### 8.1 Summary of Untouched Preregistered Run (`3.004 s`, `0` Warnings)

| Suite | Key Verified Quantities (Untouched Seeds `61001–61005`) | Verdict |
|---|---|---|
| `MULTICUT-DD-01` | Base inverse-$\chi^2$ KS `0.0076–0.0100` (`< 0.035`); irrelevant width diff $\le 5.0\times 10^{-16}$; 6/6 catalog $q_*$ exact; Target CDF KS `0.00257` ($\chi^2_2$), `0.00633` ($\chi^2_3$, Obstruction A.1), `0.00402` ($\chi^2_4$); helper coupling err $\le 7.1\times 10^{-15}$; $h=1$ log slope `1.606` | **23/23 PASS** |
| `PARITY-DYN-02` | Blind `relu`/`silu` signal-grad $\le 1.41\times 10^{-16}$, test $R^2 \approx 0$; `hinge` $H_3$ `0.9864`, `swi` 3-index `0.9926`, `cubic` `0.9940`; parity-9 deg-$\le 3$ corr `0.0`; partial-anchor curvature `-1.47355` (err `7.5e-9`), `128/128` escapes at median `3.16` (theory `3.125`) vs `0/128` ($\alpha=0$) and `0/128` (random joint) | **25/25 PASS** |
| `SHORTCUT-CAP-03` | 3A: pooled `3.6795` vs balanced `0.00018`; **3B (discriminating)**: pooled = balanced (`0.0` diff, both `3.7704`) vs normalized agreement `0.000132` (**$28{,}498\times$ lower**, `cos = 0.99999`, `0` backtracks, `160` evals); Euler ODE err `5.11e-5 -> 2.55e-5 -> 1.28e-5` | **16/16 PASS** |
| `NEURAL-DISTILL-04` | Empirical whitening err $\le 3.3\times 10^{-15}$; Signal: both `spectral-neural` (`20` steps) & `random-neural` (`37` steps) reach `cos_w = 0.99993`, `fa_uv = 0.99994`, threshold `0.4024` (true `0.40`), shift $R^2 = 0.99977$ (gain `+1.716`), 4/4 gates; Null: **`0/13`** confirmed; Dense: `full` `0.99741` (`[1,1,1,1]`) vs `rank2` `0.04783` (`[1,1,1,0]` Gate IV veto) | **23/23 PASS** |
| `REL-NEURAL-05` | Signal: `pre-pool` clean MSE `0.00019` (`distilled` `0.00005`, 4/4 gates) vs `post-pool MLP` response MSE `2.04254` (floor `2.01`, 0 gates); Null: **`0/5`** confirmed (`post MSE = 0.01004` vs `0.01`) | **10/10 PASS** |

### 8.2 Operational Playbook: Generalizing Neural Signal Discovery to Any Dataset

To apply this theory to real scientific, financial, biological, or relational datasets:

1. **Audit the Fiber First (Level 0):** Before training any model, check whether aggregation, binning, joins, or summary pooling could destroy within-group covariance, ordering, or attribution distinctions (`REL-NEURAL-05`). Place adaptive bilinear/attention binding **before** pooling whenever relational structure is suspected.
2. **Quarantine Confirmation & Deployment Splits Before Looking:** Freeze Discovery, Confirmation (multiple environments), and Untouched Shifted Deployment splits at the independent-unit level, and allocate a fixed Bonferroni Clopper–Pearson budget over the final frozen candidate slate (`Theorem 4.4`).
3. **Whiten & Cross-Fit Baselines Strictly Inside Discovery:** Estimate empirical whitening $\widehat W = \widehat\Sigma^{-1/2}$ (`Theorem D.1`) and cross-fit admissible baselines $f_0(B)$ strictly on Discovery; check residual correlation against nonlinear baseline functions (`B^2`, interactions) so underfit baselines cannot impersonate discoveries.
4. **Match Architecture Symmetry & Spectral Witnesses to Target Order (Levels 1 & 3):** Never probe centered symmetric residuals solely with unbiased ReLU/SiLU (`Theorem 2.1`). Use shifted hinges, multiplicative gates (SwiGLU / bilinear), and low-order spectral initializers (`Theorem D.3`)—and track parent binding fidelity across hierarchical stages (`Theorem C.4`).
5. **Prevent Mode Starvation & Shortcut Capture Dynamically (Levels 2 & 4):** Monitor target-specific cut conditioning $q_*(b;\ell)$ and use coverage regularization rather than pure weight decay when preserving weak signal directions (`Theorem B.3`). Across multiple environments, always compare **pooled ERM vs balanced ERM vs unit-derivative-normalized gradient agreement** (`SHORTCUT-CAP-03A/B`) with Armijo-safeguarded steps below the coupled-Hessian ceiling (`Theorem S.1`).
6. **Run Dual-Track Eligibility (Neural + Distilled):** Extract compact interpretable probes (exact 1D hinge sweeps, rank-truncated bilinear/temporal factors), but **always submit the frozen undistilled neural candidate alongside distilled probes** so dense distributed mechanisms are never silently discarded (`Theorem 4.3`).
7. **Require All Four Gates Before Claiming Discovery:** Pass Novelty (I), Directional Concordance (II), Cross-Environment Stability (III), and Untouched Shifted Deployment Utility (IV) on matched-baseline pairs—and report every rejected arm, diagnostic warning, and structural limitation openly.
