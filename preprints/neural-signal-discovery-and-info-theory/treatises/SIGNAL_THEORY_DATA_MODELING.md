# From Hidden-Information Recovery to Invariant Statistical Discovery: Extending Gnomon Signal Theory to Data Modeling & Unknown Pattern Discovery

*Co-developed by LocalSymmetry / Gnomon (Rounds 1–2, 2026-12-17) with independent Python audits and a 6-experiment preregistered NumPy/SciPy laboratory.*

- **Companion artifacts:** [INDEX.md](INDEX.md) · [PREREGISTRATION.md](PREREGISTRATION.md) · [SCORECARD.md](SCORECARD.md) · [signal_data_lab.py](signal_data_lab.py) · [results.json](results.json) · [audit_round1.py](audit_round1.py) · [round1_response.md](round1_response.md) · [round2_response.md](round2_response.md)

---

## Executive Summary

Our Dec 14–17 Gnomon theory (`Gnomon-iWSP`, `Gnomon-Activation-Probes`, `Legal-Probes`/`Price.lean`, `Circuit Engineering v2.2`) established exact structural laws for **identifiability**: when a target is recoverable on admissible fibers, which nonlinear activations access which Walsh/parity modes, and how supermodular private dimensions $c(T)$ price fault-tolerant probe banks. Yet two empirical discoveries exposed the boundary of identifiability-only theory:

1. **The Shift/Generalization Paradox (`2026-12-16_gnomon-iwsp-field`):** Recovering strictly more hidden information did not guarantee better deployed prediction. On TREC, full position recovery matched bag-of-words clean (`424` vs `421`, $p = 0.76$) and crashed `424 → 222` under a `"please"` prefix while the bag held `421 → 419`. On Banking77 (`N = 3,080`), full position recovery (`2,150`) lost `-4.74 pp` to the bag (`2,296`, $p = 1.85 \times 10^{-14}$) and `-3.18 pp` to the two-moment base (`2,248`, $p = 1.49 \times 10^{-10}$). On MNIST, a 1-pixel shift erased the `+0.64 pp` clean recovery gain (`926` base vs `925` full of `1,000`).
2. **The `30 vs 40` Conditioning Transition (`2026-12-17_gnomon-guide-check`):** On the 5 overlapping even-multiplier families (`m = 26, s = 4`), the combinatorial Dilworth minimum of `30` readings had worst-deletion $m_{123}$ noise multiplier `15,930` (and `474,724` on `30` odd rows), whereas `36` odd rows dropped it $>18{,}346\times$ to `25.88` and `40` random even rows dropped it $\sim 100\times$ to `91–172`.

This monograph resolves both phenomena and extends our signal theory into a unified calculus for **Data Modeling** and **Finding Unknown Hidden Patterns in Data**, organized around the seven-tuple

$$\mathfrak G = (\mathcal A, M_0, \mathcal W, \mathcal N, \mathcal P, \mathcal F, \mathcal L)$$

(admissible instances $\mathcal A$, retained baseline $M_0$, legal measurement/binding catalog $\mathcal W$, nuisance structure $\mathcal N$, statistical observation/deployment model $\mathcal P$, fault model $\mathcal F$, and downstream objective $\mathcal L$) and the **Four-Certificate Principle**:

> **Stop treating hidden information as a scalar to maximize.** Every candidate schema repair, feature, or discovered pattern is audited across four distinct certificates:
> 1. **Certificate I (Admissible Novelty):** $\exists\, x, x' \in \mathcal A$ with $M_0(x) = M_0(x')$ and $\phi(x) \neq \phi(x')$ (not already recoverable by a decoder on $M_0$).
> 2. **Certificate II (Nuisance Legitimacy):** $E_{\mathcal N} \subseteq E_\phi$ (exact transformation invariance), bounded shortest-path Lipschitz leakage, or certified multi-environment stability (Theorem 11).
> 3. **Certificate III (Fault-Tolerant Statistical Accessibility):** finite-sample deletion conditioning $\kappa_2(A, \ell, s; \Sigma)$ and local private-cut surplus $r_T = n(T) - (2e+a) - c(T)$ supporting the target SNR.
> 4. **Certificate IV (Independent Confirmation):** out-of-sample predictive innovation $\mathbb E[(Y - \mu_0(M_0))(\phi - \mathbb E[\phi \mid M_0])] \neq 0$ (or held-out unsupervised constraint certification) split at the true independent deployment unit (e.g., parent/entity, never child row).

### Master Status Board

| Contribution | Epistemic Status | Primary Evidence |
| :--- | :--- | :--- |
| Relational First-Loss Breakpoint, Transportation Cycles & Join-Fanout Attribution (`Thm 1A–1B, 4`) | **PROVED THEOREM** + **EXACT CHECK** | R1 §1.2–1.3, R2 §1.6; `SCHEMA-CYCLE-01` & `REL-PARENT-06` |
| Finite Schema Repair Multicover, FD Collapse & Typed NULL/`LEFT JOIN` Tag Repair (`Thm 1.5, 5, 6`) | **PROVED THEOREM** + **EXACT CHECK** | R1 §1.5, R2 §1.7–1.8; `SCHEMA-CYCLE-01` |
| Discrete Shannon Private-Bit Supermodularity (`Thm 1–3`) vs Hartley Max-Fiber Failure | **PROVED THEOREM** + **EXACT CHECK** | R1 §1.7, R2 §1.1–1.5; 0/200 Shannon vs 200/200 Hartley violations |
| Two-Fiber Decomposition ($E_N \subseteq E_M \subseteq E_T$), Shortest-Path Semigroup Tolerance & Noise–Nuisance LP Duality (`Thm 2.2, 2.3, 2.7`) | **PROVED THEOREM** | R1 §2.1–2.7 |
| Regime-2 Cross-Channel Nuisance Cancellation: Generic Rank-Tight Cut (`Thm 7`), Engineered Set-Cover NP-Hardness (`Thm 8–9`), Matched-Sign Price $2(2e+a+1)$ (`Thm 10`) | **PROVED THEOREM** + **EXACT CHECK** | R2 §2.1–2.5; `audit_round1.py` & `SCHEMA-CYCLE-01` |
| Multi-Environment Residual Stability Gate without Paired Counterfactuals (`Thm 11`) + Observational Causality Obstruction | **PROVED THEOREM** + **PREREGISTERED EMPIRICAL** | R2 §2.6; `CORR-ENV-05` (`0.0625` vs `2.969` pooled shortcut MSE) |
| Exact Variational Minimax Conflict-Cover Law (`Thm 3.3`, tightened erasures) & Closed-Form Ternary Optimum $R_* = 172/243$ (`Thm 17`) | **PROVED THEOREM** + **EXACT CHECK** | R1 §3.3, R2 §3.10–3.12; `SCHEMA-CYCLE-01` exact err `0.0` (`+18.87%` vs median) |
| Gaussian $\chi^2_{r+1}$ Surplus Law (`Thm 3.6`), Deterministic Floor Obstruction $\sigma_{\min} = O(n^{-3/2})$ (`Thm 3.9`), Nullspace Deletion Update (`Thm 20`) | **PROVED THEOREM** + **EXACT/DIST CHECK** | R1 §3.6–3.9, R2 §5.1; `STABLE-CUT-04` Parts A–B (`KS ≤ 0.0196`, `QR/SVD ≤ 3.2e-10`) |
| **Local Private-Cut Bound (`Thm 12–13`), Structured Gaussian Small-Ball Exponent (`Thm 14`), Robust Local-Surplus Law (`Thm 15`) & Stable Dilworth Truncation (`Thm 16`)** | **PROVED THEOREM** + **MIXED EMPIRICAL (PRIMARY HELD, 2 SECONDARY FAILED)** | R2 §3.1–3.8; `STABLE-CUT-04` Part C (`30 → 35 → 40` hierarchy; see §3.3 & `SCORECARD.md`) |
| Orthogonal Cross-Fitted Discovery (`Thm 4.2, 18`), Continuous Odd-Part Parity Obstruction (`Thm 4.4`), Exact Standardized Hinge Sweep (`Thm 4.7`), Held-Out Unsupervised Clopper–Pearson Certification (`Thm 19`) | **PROVED THEOREM** + **PREREGISTERED EMPIRICAL** | R1 §4, R2 §4; `INV-MIXTURE-02`, `HINGE-REGIME-03`, `CORR-ENV-05`, `REL-PARENT-06` |

---

## 1. Data Modeling: Relational & Schema Fiber Calculus

### 1.1 Pipelines as Typed Morphisms & The First-Loss Breakpoint `[PROVED THEOREM]`
Model an ETL / feature-store pipeline as a composition of typed schema morphisms

$$M = M_L \circ \cdots \circ M_1 : \mathcal A_0 \longrightarrow \mathcal A_L, \qquad \mathcal A_i = M_i(\mathcal A_{i-1}),$$

where $\mathcal A_0 = \operatorname{Inst}(\mathsf S_0)$ encodes **all** schema invariants (keys, foreign keys, functional dependencies, cardinality bounds, integrality, bag vs set semantics, missingness types, and temporal ordering).

**Theorem (Relational Fiber & First-Loss Breakpoint, R1 §1.2).** A query $T : \mathcal A_0 \to \mathcal Z$ factors through $M$ iff $M(D) = M(D') \implies T(D) = T(D')$ on $\mathcal A_0$, equivalently iff there exist intermediate factorizations $T_{i-1} = T_i \circ M_i$ on the *reachable* instance sets $\mathcal A_{i-1}$. Whenever recovery fails, there is a unique **first-loss breakpoint** $i_* = \min\{i : T \text{ does not factor through } M_i \circ \cdots \circ M_1\}$ witnessed by reachable intermediate databases $U, U' \in \mathcal A_{i_*-1}$ with $M_{i_*}(U) = M_{i_*}(U')$ and $T_{i_*-1}(U) \neq T_{i_*-1}(U')$.

*Data-modeling rule:* Never patch a feature store downstream of $i_*$ without upstream access. Pre-pooling binding must happen *before* the first-loss operator.

### 1.2 Many-to-Many Rollups, Multi-Hop Joins & Temporal Order `[PROVED THEOREM]`
- **Transportation-Cycle Attribution Criterion (R1 Thm 1A–1B):** For a nonnegative integer association table $X = (x_{ij})$ with retained row/column sums $M(X) = (X\mathbf 1, X^\top \mathbf 1)$ and edge capacities, a linear query $T_C(X) = \langle C, X \rangle$ is recoverable iff $C$ annihilates every feasible alternating cycle move $Z \in \mathcal D$. When all $2 \times 2$ switches $e_{ij} + e_{i'j'} - e_{ij'} - e_{i'j}$ are feasible, $T_C$ is recoverable iff $C_{ij} = a_i + b_j$ is purely additive.
- **Multi-Hop Join-Fanout Criterion (R2 Thm 4):** In $A \bowtie B \bowtie C$ with bridge multiplicity matrix $X$ and endpoint aggregates $a_i, b_j$, the joined query $T = a^\top X b$ changes under an elementary bridge switch by $(a_i - a_{i'})(b_j - b_{j'})$. Rolling up the bridge to margins loses attribution whenever both $a$ and $b$ are nonconstant—and a single unit swap can cause massive fanout error (e.g., $a=b=(100,1)$ yields $10{,}001$ vs $200$ under identical margins).
- **Minimal Separable Binding Rank (R1 §1.5):** Over unrestricted continuous zero-margin variations, recovering $T_C$ via bilinear pre-aggregation probes $a_h^\top X b_h$ requires exactly $r_{\min} = \operatorname{rank}(P_I C P_J)$ bindings (where $P_I = I - \frac{1}{|I|}\mathbf 1\mathbf 1^\top$). Over *finite* integer tables, a single radix binding like $(1,3,9) X (0,1,2)^\top$ can separate all $6$ permutation matrices—demonstrating how discrete admissibility beats linear rank counting (at the cost of dynamic range).
- **Temporal Order Binding (R1 §1.4):** For timestamped child events $(a_i, b_i)$, the antisymmetric pre-pooling binding

$$R_{\mathrm{ord}} = \sum_{i < j} (a_i b_j - b_i a_j) = \sum_j \Bigl[\Bigl(\sum_{i<j} a_i\Bigr) b_j - \Bigl(\sum_{i<j} b_i\Bigr) a_j\Bigr]$$

computes in $O(n \log n)$ via prefix sums, is invariant to physical database row order (a nuisance), and flips sign under true temporal reversal (the signal).

### 1.3 Minimal Schema Repair, Functional Dependencies & Typed Missingness `[PROVED THEOREM]`
- **Separation Multicover (R1 §1.5):** On a finite admissible domain $\mathcal A$ with collision set $\mathcal C_T = \{(D, D') : M_0(D) = M_0(D'),\, T(D) \neq T(D')\}$ and candidate bindings $p_1, \dots, p_k$, minimum-cost repair tolerating $e$ arbitrary column corruptions and $a$ erasures is the exact integer program $\min w^\top z$ s.t. $H z \ge (2e + a + 1)\mathbf 1$, $z \in \{0,1\}^k$, where $H_{cj} = \mathbf 1\{p_j(D) \neq p_j(D')\}$. Replacing (rather than supplementing) a column requires including *all* $T$-distinct pairs so re-encoding cannot create new collisions. For unconstrained binary repairs, $b_{\min} = \lceil \log_2 \max_y K_y \rceil$.
- **FD Recovery Collapse (R2 Thm 5):** Enforcing a functional dependency $X \to Y$ restricts admissible differences $\mathcal D_M(\mathcal A_{\mathrm{FD}}) \subseteq \mathcal D_M(\mathcal A_0)$ and makes every occupied $X$-group recoverable from $(n_x, \sum y_i)$ via $y_x = (\sum y_i)/n_x$, collapsing non-FD collisions like $(0,2)$ vs $(1,1)$. *Qualification:* an FD alone ensures instance-wise constancy, not cross-instance lookup if all $Y$ values are dropped.
- **Typed `NULL` Conflation & `LEFT JOIN` Tag Repair (R2 Thm 6):** `COALESCE(x, 0)` creates the fiber $\{0, \bot\}$, repaired elementwise by $(C(x), \mathbf 1\{x = \bot\})$ and pre-pooling by anchor-weighted missingness $\sum_i a_i \mathbf 1\{x_i = \bot\}$. For a `LEFT JOIN`, value-nullness alone cannot separate *absent child* from *present child with `NULL` value*; two bits $(b_{\mathrm{match}}, b_{\mathrm{null}})$ are necessary and sufficient to keep `absent`, `present_unknown`, and `present_zero` distinct.

### 1.4 Multi-Source Fault Pricing: Whole-Feed Cuts & Discrete Shannon Supermodularity `[PROVED THEOREM + OBSTRUCTION]`
- **Source-Block Cut Criterion (R1 §1.6):** When entire upstream feeds can fail (common-mode feature-store failures), generic recovery after losing up to $s$ feeds holds iff

$$n(T) - \operatorname{TopSum}_s(n_j : j \in T) \ge c(T) \qquad \forall\, T \subseteq [k].$$

If any single feed has $c(\{j\}) > 0$, replicating columns derived solely from feed $j$ cannot survive losing feed $j$.
- **Three Distinct Discrete Prices (R1 §1.7, R2 Thm 1–3):** Worst-case max-fiber log cardinality $c_{\mathrm{disc}}(T) = \log_2 \max_y |F_{y,-T}|$ is **NOT supermodular** (counterexample $\mathcal A = \{00, 10, 01\}$ gives $1 + 1 > \log_2 3$; violated on **200/200** random 4-source schemas in `SCHEMA-CYCLE-01`). Replacing it with **Shannon private information**

$$c_H(T) := H(X \mid B, M_{-T}) = H(X \mid B) - H(M_{-T} \mid B)$$

restores **exact supermodularity** on every finite schema and distribution via strong subadditivity (`0/200` violations, min slack `-6.66e-16`), yields necessary fault-tolerant bit-capacity cuts $\sum_{j \in T,\, (j,h)\notin D} b_{j,h} \ge c_H(T)$, and matches the exact asymptotic Slepian–Wolf distributed coding region (Theorem 3). *Obstructions:* (i) pointwise rounding $\lceil c_H(T) \rceil$ and target-only conditional entropy $H(T_0 \mid M_{-T})$ (e.g., $T_0 = X_1 \oplus X_2$) can violate supermodularity; (ii) $c_H$ is strictly looser than one-shot zero-error separation on skewed distributions like $P = (0.98, 0.01, 0.01)$. Hence discrete schemas keep three distinct prices: Shannon cuts (average capacity), max-fiber (worst-case ambiguity), and separation multicover (exact one-shot repair).

---

## 2. Nuisance-Invariant Hidden-Information Geometry (Resolving the Shift Paradox)

### 2.1 The Two-Fiber Decomposition & Semigroup Tolerance `[PROVED THEOREM]`
Given nuisance relation $\mathcal N \subseteq \mathcal A \times \mathcal A$ with equivalence closure $E_N$, representation fibers $E_M$, and target equivalence $E_T$, define:
- **Information blindness:** $\mathcal B(M, T) = E_M \setminus E_T$,
- **Nuisance leakage:** $\mathcal L(M, \mathcal N) = E_N \setminus E_M$.

An ideal informative invariant representation satisfies the **Two-Fiber Inclusion**:

$$E_N \subseteq E_M \subseteq E_T.$$

Because real nuisances (e.g., `"please"` prefixes or 1-pixel image shifts with cropping) are often non-invertible semigroups whose full equivalence closure collapses distinct classes (Round 1 Failure 3), we replace exact invariance with the **Shortest-Path Tolerance Theorem (R1 §2.3)**: assign undirected edge $M(x) \leftrightarrow M(x')$ length $\gamma d_N(x, x')$ for each $(x, x') \in \mathcal N$ and let $d_G$ be the shortest-path pseudometric on $\mathcal Y$. A $\gamma$-Lipschitz decoder with uniform target error $\le \varepsilon$ exists iff

$$\varepsilon \ge \varepsilon_* := \frac{1}{2} \sup_{x, x' \in \mathcal A} \bigl[\, |T(x) - T(x')| - d_G(M(x), M(x')) \,\bigr]_+.$$

### 2.2 When Does Adding Information Hurt? `[PROVED THEOREM]`
Adding a non-invariant feature $p$ cannot worsen the *oracle* minimax robust risk over a predictor class that is allowed to ignore $p$ (R1 §2.8). Degradation occurs for **fixed or empirically trained predictors**:
- **Classification (R1 §2.8):** Relative to invariant $h_0$, a richer classifier $h_1$ with adversarial failure event $U_1(x, y) = \{\exists x' \in \mathcal N(x) : h_1(x') \neq y\}$ satisfies

$$R_{\mathrm{adv}}(h_1) - R_{\mathrm{adv}}(h_0) = \Pr(h_0(X) = Y,\, U_1) - \Pr(h_0(X) \neq Y,\, U_1^c).$$

- **Regression (R1 §2.8):** For $h_1 = h_0 + g$ and baseline residual $r_0 = Y - h_0(X)$, deployment shift $Q$ strictly degrades squared error iff $2\,\mathbb E_Q[r_0 g] < \mathbb E_Q[g^2]$.

Thus we distinguish **representation leakage** ($\mathcal L(M, \mathcal N) \neq \varnothing$) from **decision leakage** ($\exists (x,x') \in \mathcal N : f(M(x)) \neq f(M(x'))$).

### 2.3 Linear Quotient Cuts, Noise–Nuisance LP Duality & Regime-2 Cancellation `[PROVED THEOREM]`
Let $L = \operatorname{span}\{x' - x : (x, x') \in \mathcal N\}$ and $H = L^\perp$.
1. **Regime 1 — Individually Invariant Channels (R1 §2.4):** Restricting legal families to $W_j^N = W_j \cap L^\perp$ on the unresolved quotient $Q_N = V_N / L$ yields an exact supermodular **Nuisance-Quotient Cut Theorem** $n(T) \ge c_N(T) + 2e + a$ with Dilworth pricing $N_s^N = \max_\pi \sum_{T\in\pi}(c_N(T) + s)$.
2. **Noise–Nuisance Minimax Duality (R1 §2.7):** Under $y = Ax + Hz + \xi$ with $\|z\|_p \le \rho$, $\|\xi\|_\infty \le \eta$, and $e$ corruptions + $a$ erasures, exact minimax absolute error for $\ell^\top x$ is

$$\max_{|D| \le 2e+a}\; \min_{A_{-D}^\top u = \ell} \bigl(\eta \|u\|_1 + \rho \|H_{-D}^\top u\|_q\bigr).$$

Letting $\rho \to \infty$ forces exact invariance $H_{-D}^\top u = 0$, generalizing matched-sign orthogonal cancellation ($R_+ + R_-$) to the universal projector $P_N = I - C C^\dagger$ (R1 §2.6).
3. **Regime 2 — Cross-Channel Cancellation (R2 Thm 7–10):** When individual families leak nuisance ($\sum_j (W_j \cap H) \subsetneq (\sum_j W_j) \cap H$), combined accessible rank $\dim(W(S) \cap H)$ is **not submodular**, and **generic** vs **engineered** designs diverge sharply:
   - **Generic Regime-2 Cut Theorem (Thm 7):** For surviving row counts $b$, generic rows span a subspace containing $H$ iff $R_H(b) = R(b)$, where $R(b) = \min_S [r(S) + b(S^c)]$ and $R_H(b) = \min_S [\dim(H + W(S)) + b(S^c)]$, equivalently iff $H \subseteq W(S_{\max}(b))$ for the largest rank-tight family core $S_{\max}(b)$. Thus generic cross-channel cancellation works by comparing *two* ordinary submodular rank systems.
   - **Engineered Regime-2 Pricing (Thm 8–9 + Obstruction):** Designing specific aligned rows across families solves $N_{\mathrm{eng}}(H) = \min_{\sum Z_j = H_0,\, \mathrm{row}(Z_j)\subseteq W_j} \sum_j \operatorname{rank}(Z_j)$ and is **NP-hard** (exact reduction from Set Cover even at $s = 0$). Under $s = 2e+a$ deletions, a matched-sign pair $(D+C, D-C)$ costs exactly $N_{\mathrm{pair}} = 2(2e + a + 1)$ separate channels vs $2e + a + 1$ if canceled before the failure boundary (Thm 10).

### 2.4 Multi-Environment Stability Without Paired Counterfactuals `[PROVED THEOREM + OBSTRUCTION]`
When paired counterfactuals $(x, gx)$ do not exist, observe multiple environments $e \in \mathcal E$ and estimate the environment-specific residual regression slope $\theta_e = \mathbb E[(Y - \mu_e(B)) Z_e \mid E=e] / \mathbb E[Z_e^2 \mid E=e]$ where $Z_e = \phi(X) - \mathbb E[\phi(X) \mid B, E=e]$.

**Theorem 11 (Multi-Environment Residual Stability Gate, R2 §2.6).** Given simultaneous $(1-\alpha)$-confidence intervals $I_e = [L_e, U_e]$ across tested candidates and environments, tolerance $\delta_{\mathrm{env}} > 0$, and minimum effect $\theta_{\min} > 0$:
- **STABLE POSITIVE** iff $\min_e L_e > \theta_{\min}$ and $\max_e U_e - \min_e L_e \le \delta_{\mathrm{env}}$ (and symmetrically for negative),
- **UNSTABLE** iff $\max_e L_e - \min_e U_e > \delta_{\mathrm{env}}$,
- **UNDER-RESOLVED** otherwise.

*Critical Obstruction (R2 §2.6):* Observational stability certifies stability *across observed training environments*; it can never distinguish a causal invariant from a shortcut whose confounding mechanism stays identical across all training environments and flips only in deployment.

---

## 3. Finite-Sample Statistical Cuts & The Stable Dilworth Hierarchy (Solving `30 vs 40`)

### 3.1 Statistical Deletion Conditioning & Exact Variational Minimax Risk `[PROVED THEOREM]`
Under empirical sampling $\widehat y = Ax + Z/\sqrt N$ with covariance $\Sigma \succ 0$ and strong adversarial corruption of up to $e$ channels plus $a$ adversarial-location revealed erasures ($s = 2e+a$), define the covariance-aware deletion condition number

$$\kappa_2(A, \ell, s; \Sigma) = \max_{|D| \le s} \min_{A_{-D}^\top u = \ell} \sqrt{u^\top \Sigma_{-D,-D} u} = \max_{|D| \le s} \sqrt{\ell^\top (A_{-D}^\top \Sigma_{-D,-D}^{-1} A_{-D})^\dagger \ell}.$$

- **Gaussian Statistical Cut Bounds (R1 §3.2):** With $K_s = \sum_{d=0}^s \binom{n}{d}$, minimax expected absolute error satisfies $\sqrt{\frac{2}{\pi}}\frac{\kappa_2}{\sqrt N} \le R_* \le \frac{\kappa_2}{\sqrt N}\sqrt{2\log(2K_s)}$ (and $1-\delta$ confidence radius $\frac{\kappa_2}{\sqrt N}\sqrt{2\log(2K_s/\delta)}$ for sub-Gaussian $Z$). A hidden signal gap $\Delta$ has a four-state classification (*algebraically absent / nuisance-inaccessible / below statistical resolution / statistically resolvable*), with Gaussian binary-testing error $\ge \Phi(-\sqrt N |\Delta| / (2\kappa_2))$.
- **Exact Variational Conflict-Cover Law (R1 §3.3, R2 §3.10):** Because contaminated location ($A = \mathbf 1_n$) incurs an extra $\Omega(e/(n\sqrt N))$ penalty beyond $\kappa_2/\sqrt N$ (R1 §3.4), the exact minimax risk under finite-second-moment noise $Z$ and strong adversarial corruptions + adversarial-location erasures (with fixed/random revealed erasures handled by restricting $\mathcal D$ or averaging $R_*^{(A_0)}$ per R2 §3.10) is the infinite-dimensional fractional vertex cover

$$R_* = \inf_{r \ge 0} \bigl\{\,\mathbb E[r(Z)] : r(z) + r(z') \ge d_s(z, z')\ \forall\, z, z'\,\bigr\},$$

where $d_s(z, z') = \sup\{|\lambda(v)| : v \in \operatorname{range}(A),\, v_{-D} = (z - z')_{-D},\, |D| \le s\}$.
- **Closed-Form Exact Solution (R2 Thm 17):** For $A = \mathbf 1_5$, $e = 1$ ($s=2$), and $Z_i \overset{\mathrm{i.i.d.}}{\sim} \operatorname{Unif}\{-1, 0, +1\}$, the optimal conflict-cover radius is $r^*(z) = 0$ at $z = 0$, $1$ if $\max(\#\{-1\}, \#\{+1\}) \ge 3$, and $1/2$ otherwise, yielding exact minimax risk $R_* = 172/243 \approx 0.707819$—beating the sample median ($212/243 \approx 0.872428$) by **18.87%** (`SCHEMA-CYCLE-01` verified `err = 0.0` exhaustively across all 243 states).

### 3.2 Explaining the `30 vs 40` Phase Transition: Local Private-Cut Conditioning & Stable Dilworth Truncation `[PROVED THEOREM]`
Four coupled theorems now explain the exact mechanism of the `30 → 35 → 40` stability transition:

1. **Exact-Floor Deterministic Obstruction (R1 Thm 3.9):** Even for *deterministically engineered* full-spark frames at $n = m + s$ ($s \ge 2$), complementary orthogonal submatrices ($\sigma_{\min}(Q_{-D}) = \sigma_{\min}(H_D)$) plus 2D angular pigeonhole force $\sigma_{\min}(A_{-D}) \le \|A\|_{\mathrm{op}}\sqrt{2s/n}\,\pi/(\lceil n/2\rceil - s + 2) = O(n^{-3/2})$ for some $s$-deletion.
2. **Isotropic Gaussian Surplus Law (R1 Thm 3.6):** For $A_{ij} \sim \mathcal N(0, 1/m)$ and surplus $r = n - s - m \ge 0$, every fixed deletion obeys $\kappa_D^2 \overset{d}{=} m / \chi^2_{r+1}$, shifting the tail from Cauchy $t^{-1}$ (infinite mean at $r=0$) to $t^{-(r+1)}$ (finite variance for $r \ge 2$).
3. **Local Private-Cut Amplification Bound (R2 Thm 12–13):** For any family subset $T \subseteq [k]$ with private primal space $V_T = W(T^c)^\perp$ ($\dim V_T = c(T) > 0$, orthonormal basis $Q_T$) and restricted target $\ell_T = Q_T^\top \ell \neq 0$, every row outside $T$ annihilates $V_T$, forcing

$$\kappa_p(A, \ell, s) \ge \max_{\substack{T : c(T) > 0 \\ \ell_T \neq 0}} \kappa_p(A_{I_T} Q_T, \ell_T, s) \quad (p = 1, 2),$$

and under general correlated covariance $\Sigma \succ 0$, $\kappa_2(A, \ell, s; \Sigma) \ge \max_T \kappa_2(A_{I_T} Q_T, \ell_T, s; \Sigma_{T \mid T^c})$ via the conditional Schur complement $\Sigma_{T \mid T^c}$ (not the marginal $\Sigma_{TT}$, which fails under negative noise correlation).
4. **Structured Gaussian Small-Ball Exponent & Stable Dilworth Truncation (R2 Thm 14–16):** For independent nondegenerate Gaussian rows drawn inside arbitrary overlapping linear families $W_1, \dots, W_k \subseteq \mathbb R^m$, let $r_T = n(T) - s - c(T)$ and $r_{\min} = \min_{T: c(T)>0} r_T$. By spherical dyadic annulus decomposition and linear optimization over monotone scale polytopes, the uniform worst-deletion amplification $K_s(A) = \max_{|D|\le s} \sigma_{\min}(A_{-D})^{-1}$ obeys

$$\mathbb E[K_s(A)^p] < \infty \iff p < r_{\min} + 1 \iff n(T) \ge c(T) + s + \lfloor p \rfloor \quad \forall\, T : c(T) > 0.$$

Under the essential-catalog hypotheses of `Price.lean`, the **exact minimum bank size for finite $p$-th worst-deletion moment across all targets** is the **Stable Dilworth Truncation**:

$$N_s^{(p)} = \max_\pi \sum_{T \in \pi} \bigl(c(T) + s + \lfloor p \rfloor\bigr).$$

Applied to the audited five-even-family catalog ($c(\{j\}) = 2$, $m = 26$, $s = 4$):

$$\underbrace{30\ [6,6,6,6,6]}_{\text{Identifiability }(r_{\min}=0,\ \mathbb E[K_s]=\infty)} \;\longrightarrow\; \underbrace{35\ [7,7,7,7,7]}_{\text{Finite mean }(r_{\min}=1,\ \mathbb E[K_s^2]=\infty)} \;\longrightarrow\; \underbrace{40\ [8,8,8,8,8]}_{\text{Finite mean-square }(r_{\min}=2,\ \mathbb E[K_s^2]<\infty)}.$$

*Algorithmic accelerator (R2 Thm 20):* Using an orthonormal basis $K$ of $\ker(A^\top)$ and thin QR of the tiny $s \times (n-m)$ deleted slice $K_D^\top = Q_D R_D$, exact minimum-$\ell_2$ deletion amplification updates in $O(s^2 (n-m))$ via $\kappa_D^2 = \|u_0\|_2^2 + \|R_D^{-\top} u_{0,D}\|_2^2$, enabling `1.49 million` exhaustive 4-deletions in `7.5 seconds` on a single CPU thread (cross-checked against dense SVD to `3.16e-10`).

### 3.3 Honest Empirical Scope Check on `STABLE-CUT-04` Part C `[PREREGISTERED EMPIRICAL]`
On 5 fresh preregistered seeds (`621731..621779`) sampling Gaussian rows inside the real `even30.json` family spans:
- Every exact assertion held with `0.0` violations (including Theorem 12's local lower bound `38 > 35` on **5/5 seeds** by `1.75×–3.86×`).
- The primary prediction `median(kappa_38 / kappa_35 on priv0) > 1.0` **HELD** (`1.458`), and the orthogonal control `median(kappa_30 / kappa_38 on m123)` **HELD** (`16,762×`).
- **Two secondary finite-seed effect-size predictions FAILED:** `median > 2.0` (`1.458`) and `5/5 seeds > 1` (`3/5` seeds). Because `35` (`r_min = 1`) still has infinite second moment and fewer outside cancellation rows than `38`, `35` can still lose globally to `38` on individual draws where family 0 avoids an extreme Cauchy event. By contrast, **Stable Dilworth Level 3 (`40`, $r_{\min}=2$) beat both `35` and `38` on 5/5 seeds for both targets** (`priv0` median `15.4` vs `52.7`/`62.7`; `m123` median `10.6` vs `61.9`/`21.6`).
- Exploratory singular-vector attribution on frozen `even30` showed its worst deletion `[1, 7, 13, 19]` strikes 4 distinct families with all local $\beta_T \ge 0.178$ vs global $\sigma_{\min} = 1.03 \times 10^{-4}$—diagnosing a **mixed global alignment across all five overlapping families** at the floor rather than a single-family bottleneck.

---

## 4. Finding Unknown Hidden Patterns in Data: The Four-Certificate Discovery Engine

### 4.1 Population Decomposition & Cross-Fitted Orthogonalization `[PROVED THEOREM + OBSTRUCTION]`
For any candidate feature $\phi(X)$ beyond baseline $B = M_0(X)$, let $\phi^\perp = \phi(X) - \mathbb E[\phi(X) \mid B]$. For *any* baseline model $f(B)$ (even severely underfit!), the **Orthogonal Residual Discovery Identity (R1 §4.2)** guarantees

$$\mathbb E[(Y - f(B))\phi^\perp] = \mathbb E[(\mu(X) - \mu_0(B))\phi^\perp], \qquad \Delta_{\mathrm{risk}}(\phi) = \frac{\mathbb E[Y\phi^\perp]^2}{\mathbb E[(\phi^\perp)^2]}.$$

When nuisance models $F \approx f_0(B)$ and $H \approx h_0(B)$ are cross-fitted on disjoint deployment units, **Theorem 18 (R2 §4.2)** gives the exact second-order bias bound

$$|\mathbb E[(Y - F(B))(\phi - H(B))] - S_0| \le \|F - f_0\|_2 \|H - h_0\|_2.$$

*Two critical safeguards:*
1. **Order-specific projection vs full conditioning (R2 §4.1):** For higher-order discovery, project onto the closed linear span $\mathcal H_{\le k-1}$ of lower-order functions—never condition nonparametrically on all raw coordinates in a $k$-tuple, which would erase the $k$-way interaction itself.
2. **Impossibility of universal bias estimation (R2 §4.3–4.4):** Separating estimation error $\|F - f_0\|_2^2$ from irreducible noise $\mathbb E[\operatorname{Var}(Y \mid B)]$ is impossible without assumptions (proven via high-cardinality hashing World A vs World B). Whenever bounded validation losses and irreducible-variance lower bounds $(v_Y, v_\phi)$ are declared (taking $0$ conservatively if unknown), Hoeffding yields an explicit bias-aware threshold $\widehat S > \sqrt{U_Y U_\phi} + M_S \sqrt{2\log(2K/\alpha)/N_{\mathrm{conf}}}$, turning under-resolved baseline fitting into an explicit `UNDER-RESOLVED` state rather than a false discovery.

### 4.2 Generalizing Our Nonlinear Probe Toolkit Beyond the Boolean Cube `[PROVED THEOREM]`
1. **Continuous Odd-Part Parity Obstruction (R1 Thm 4.4):** For *any* centrally symmetric continuous distribution ($X \overset{d}{=} -X$) and any activation satisfying $\sigma(z) - \sigma(-z) = az$ (ReLU, SiLU, symmetric GELU, softplus), every unbiased ridge probe $\sigma(w^\top X)$ is orthogonal to every odd function $g(X)$ orthogonal to linear coordinates—generalizing our 26-mode Boolean parity blind spot to continuous data.
2. **Higher-Order Mixtures & Why Single-Mode Sign Codes Fail (R1 Thm 4.6):** On $F = \chi_A + \frac{1}{2}\chi_B$, $\operatorname{sign}(F) = \chi_A$ everywhere, blinding any sign-only mode code to $\chi_B$. Amplitude-retaining orthogonal matching pursuit + joint refit recovers full sparse mixtures under coherence condition $\beta_{\min} > (2k-1)\mu \beta_{\max} + 2\tau$, verified on `INV-MIXTURE-02` (`beta = [1.020, 0.485]`, shifted MSE `0.970` vs shortcut `6.005`, `7/200` null false confirmations).
3. **Exact Standardized Projected Hinge Sweep (R1 Thm 4.7, R2 §3):** Unlike the unnormalized hinge score $H(t)$, the standardized projected score $S(t) = |r^\top P h(t)| / \|P h(t)\|_2$ can attain its global maximum strictly *between* data knots! On each inter-knot interval where $P h(t) = v - t w$, differentiating $S(t)^2 = (\alpha - \beta t)^2 / (a - 2bt + ct^2)$ yields a single exact rational stationary point $t_* = (\beta a - \alpha b)/(\beta b - \alpha c)$ (verified to `10^{-12}` on an interior knot in `audit_round1.py`). Its finite-sample grid selection accuracy obeys the exact Gaussian pairwise-contrast bounds $1 - \sum_{j\neq *} p_j(\sigma) \le P_{\mathrm{success}}(\sigma) \le 1 - \max_{j\neq *} p_j(\sigma)$ (`HINGE-REGIME-03` max band deviation `0.00056` across `4,096 × 7` trials).
4. **Relational Simpson Reversals, Parent-Unit Splitting & Unsupervised Constraints (R1 §4.8, R2 §4.6–4.7):**
   - Pre-pooling within-group covariance $B_g = \sum_{i:G_i=g} X_i Y_i - (\sum X_i)(\sum Y_i)/n_g$ diagnoses exact Simpson reversals (`REL-PARENT-06`: every parent slope $\in \{1, 3\} > 0$, aggregate slope `-0.401`).
   - **Unit-of-deployment splitting (Failure 8):** Splitting child rows instead of parent entities produced a **`40.6×` memorization illusion** on pure noise (`0.0246` vs exact formula `43/1664 = 0.0258`, true unseen-parent MSE `1.000`).
   - **Unsupervised Constraint Discovery (R2 Thm 19):** Without any label $Y$, self-supervised missing-coordinate residualization (Mode A) or held-out Clopper–Pearson constraint bounds $U_\theta = \operatorname{Beta}^{-1}(1 - \alpha/K;\, V+1, N-V)$ (Mode B) certify hidden near-constraints while remaining gated by Certificates I–IV (`REL-PARENT-06`: recovered pairwise-independent 2%-violation parity $UVW=1$ with FWER upper bound `0.0268 < 0.04`, env-gap upper bound `0.0144 < 0.03`, and clean rejection of both independent-fair and within-env-permuted nulls).

---

## 5. Summary of the Six-Experiment Preregistered Lab (`signal_data_lab.py`)

All six experiments were frozen in [PREREGISTRATION.md](PREREGISTRATION.md) before authoring code and executed once in **9.91 seconds** (pure NumPy/SciPy, single-threaded BLAS). Full table in [SCORECARD.md](SCORECARD.md).

| Experiment | Core Result | Negative Controls | Verdict |
| :--- | :--- | :--- | :--- |
| **`SCHEMA-CYCLE-01`** (0.88s) | 6 matchings = 1 fiber; 7-bit simplex `294/294`; FD + `NULL`/`LEFT JOIN` repairs exact; `0/200` Shannon vs `200/200` Hartley violations; Regime-2 Thm 7 exact; Thm 17 ternary decoder `172/243` (`err = 0.0`, `+18.87%` vs median `212/243`) | Additive binding = 1 value; FD-free & `COALESCE` collisions verified | **ALL HELD** |
| **`INV-MIXTURE-02`** (0.12s) | Recovers exact 2-mode mixture `{(0,1,2),(3,4,5)}` invisible to 1st/2nd marginals & sign-only codes; shifted MSE **`0.970`** vs baseline `2.236` vs shifted shortcut **`6.005`** | `7/200` null false confirmations (`p_null = 0.049375`, tail `p = 0.868`) | **ALL HELD** |
| **`HINGE-REGIME-03`** (0.75s) | Recovers gated hinge `t = 0.3` orthogonal to quadratic controls (`2.1e-14`); SNR sweep (`4,096 × 7`) matches analytical band to `0.00056` | Lower-order null resid `3.1e-13`; noisy null `10/200` (`5.0%`) | **ALL HELD** |
| **`STABLE-CUT-04`** (7.50s, 1.49M dels) | **A:** $\chi^2_{1,7,11}$ KS `0.011–0.020` (`p ≥ 0.42`). **B:** $\kappa_{30}/\kappa_{40} = 58{,}903\times$; orthogonal 10-row surplus leaves $\kappa_{30}$ unchanged (`8.5e-11`). **C (`even30.json`):** exact local LB holds 5/5 (`1.75–3.86×`); primary `median R_priv = 1.458 > 1` & `R_123 = 16,762×` **HELD**; Level-3 `40` wins 5/5 (`15.4` vs `52.7`/`62.7`) | Adversarial orthogonal surplus (`8.5e-11`); QR-vs-SVD cross-check `≤ 3.16e-10` | **PRIMARY HELD; 2 SECONDARY FAILED** (`>2.0`, `5/5`) |
| **`CORR-ENV-05`** (0.09s) | Without paired counterfactuals, cross-fitted spline residualization + Multi-Env Stability Gate rejects `B^2` (`10^{-31}`), phantom `tanh(X1 X2)` (CIs span `0`), and drifting shortcut (`unstable`, `range_lo = 0.446`), certifying only `triple_(0,1,2)`; shifted MSE **`0.0625`** vs baseline `1.060` vs pooled shortcut `2.969` vs naive raw `3.843` | `Y_null = L + 0.25 xi`: **`0/13`** false confirmations; nuisance bias UB `0.0361` | **ALL HELD** |
| **`REL-PARENT-06`** (0.11s) | `0/24,576` errors reconstructing `R, C, T`; permutation-invariant; exact Simpson reversal (`[1,3]` vs `-0.401`); unseen-parent MSE `6.03 → 5.05 → 2.04 → 1.001`; unsupervised discovery recovers `UVW=1` (`viol UB = 0.0268`, `env gap UB = 0.0144`) | Row-split leakage trap (`0.0246` vs `1.000`, `40.6×` illusion); `Y_null = eta` rejected `[F,F]`; key-salt `p=0.359`; both unsupervised nulls `p=1.0` | **ALL HELD** |

---

## 6. Hard Obstructions, Honest Boundaries & Next Research Frontier

### What Remains Strictly Impossible or Open
1. **Non-Gaussian structured row distributions (Open):** Theorem 15–16 characterizes exact inverse-moment thresholds for nondegenerate Gaussian draws inside legal subspaces. Proving sharp quantitative small-ball constants (beyond moment finiteness) for discrete-sign activation rows, bounded unit-norm vectors, or deterministic structured frames (like `even30`/`odd36`) remains open.
2. **Engineered Regime-2 fault pricing (NP-hard):** Finding optimal cross-family nuisance-canceling rows is Set-Cover hard even without faults; developing tight convex/SDP relaxations (e.g., nuclear-norm surrogates for $\sum_j \operatorname{rank}(Z_j)$) with exact dual certificates is an open algorithmic target.
3. **High-dimensional continuous discovery & non-identifiable shifts:** Exhaustive $k$-way dictionary screening faces the $\binom{d}{k}$ multiplicity wall ($N \gtrsim (\sigma^2/\beta^2) k \log(ed/k)$), and no observational multi-environment test can detect a confounding shortcut whose mechanism never varies across training environments.
4. **Formalizing the Round 1–2 theorems in Lean 4:** The highest-leverage formalization candidates extending `Price.lean` are: (i) Theorem 12–13 (Local Private-Cut Bound + Schur complement), (ii) Theorem 7 (Generic Regime-2 Cut via two submodular rank systems), (iii) Theorem 16 (Stable Dilworth Truncation $N_{s, r_*}$ directly reusing `Price.lean`), and (iv) Theorem 17 (exact ternary minimax risk $172/243$).

---

### Operational Playbook for Data Modeling & Pattern Discovery
```text
1. PROVE WHAT IS ALREADY RECOVERABLE:
   Run admissible-fiber audit (with FDs, keys, cardinality caps, typed NULLs)
   and nonlinear baseline orthogonalization BEFORE declaring hidden information.
2. DECLARE NUISANCES & SPLIT UNITS FIRST:
   Separate physical nuisances from semantic signals; fix parent/entity split units;
   enforce E_N <= E_M <= E_T (or multi-environment stability bounds).
3. PRICE FAULTS & CONDITIONING AT EVERY PRIVATE CUT:
   Satisfy source-block resilience (no single-feed private cut c({j}) > 0) and
   Stable Dilworth local surplus r_T = n(T) - (2e+a) - c(T) >= 2 for finite variance.
4. SEARCH, DIAGNOSE BIAS, THEN CONFIRM INDEPENDENTLY:
   Run pre-pooling bindings, higher-order pursuit, and exact hinge sweeps on discovery;
   audit nuisance-product bias; confirm on untouched units & shifted environments.
```
