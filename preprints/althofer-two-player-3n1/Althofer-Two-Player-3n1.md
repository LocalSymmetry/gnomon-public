# Local Forcing, Semigroup Structure, and a 60.6% Lean-Verified Exclusion Cover for the Two-Player $3n \pm 1$ Game

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

## 1. Problem Statement and Honest Frontier Summary

Consider the two-player $3n \pm 1$ game introduced by Ingo Althöfer, Michael Hartisch, and Zipproth (ACG 2023, LNCS 14528). The state space is the positive odd integers $\mathbb{O} = \{1, 3, 5, \dots\}$ with terminal losing position $1 \in L$. From any odd integer $n \ge 3$, the player to move chooses between:
$$
S(n) = \operatorname{odd}(3n + \sigma(n)) < n, \qquad G(n) = \frac{3n - \sigma(n)}{2} > n, \qquad \sigma(n) = \begin{cases}+1 & n \equiv 1 \pmod 4,\\ -1 & n \equiv 3 \pmod 4.\end{cases}
$$
Under Zermelo's retrograde partition $\mathbb{O} = W \sqcup L \sqcup D$ (where a position is in $W$ if it has an $L$-child, in $L$ if both children are in $W$, and in $D$ otherwise), the open conjecture is that the draw set is empty ($D = \emptyset$).

We do **not** settle $D = \emptyset$ globally (nor find a counterexample), and we make **no prize claim**. What we establish and **machine-verify in Lean 4.36.0's pure kernel** (zero dependencies beyond `Init`, zero `sorry`, zero `native_decide` / `Lean.ofReduceBool`, zero custom axioms) is a structural theory of the semigroup $\langle S, G \rangle$, a Grand Trichotomy of $\mathbb{O}$, an exact **100% High-$v_2$ Seam Escape & Mode-`DW` Wave Theorem**, an **unconditional global multi-step forced-descent cover (`29.8950% > 2/7`, zero minimality assumption)**, an **exact global Escalator Reduction theorem**, an **exact pure-`Nat` Althöfer–Terras Branching Transfer-Matrix Theorem**, and a **`60.6086%` (`89,371 / 147,456 > 3/5`) Lean-certified universal $\min(D)$-exclusion cover** (`16,416` structurally disjoint $(2, 9)$-adic progressions).

---

## 2. The Grand Trichotomy and Semigroup Structure

### 2.1 Parity Conservation and Exact Confluences (`AlthoferGame.lean`, `AlthoferTrichotomy.lean`)

Equating affine slopes $3^{|w_1|}/2^{K_1} = 3^{|w_2|}/2^{K_2}$ forces $|w_1| = |w_2|$ and $K_1 = K_2$: every universal affine identity in $\langle S, G \rangle$ is even-length (bipartite). Modulo $128$, there are $17$ primitive length-$\le 4$ identities (`SG = GS`, `GGS = SGG`, `GSS = SSG`, `GSG = SGS`, etc.). Moreover, $3 \nmid S(n)$ and $3 \nmid G(n)$ for every odd $n$, and $G : \mathbb{O} \to \mathbb{O}$ is globally injective.

**Theorem 1 (Grand Trichotomy — `AlthoferTrichotomy.grand_trichotomy`).** *Every odd integer $n \ge 3$ with $S(n) \ge 3$ belongs to exactly one of three mutually exclusive residue regimes modulo $32$:*

| Regime | Exact Identity / Property | Residues mod 32 | Density | Local Zermelo Forcing Law |
|---|---|---|---|---|
| **Pillar 1 (Diamond)** | $S(G(n)) = G(S(n))$ | `1, 13, 15, 17, 19, 31` | $3/8 = 37.5\%$ | `diamond_neL_W_forces_L`: $n \neq L \land G(n) = W \implies G^2(n) = L$; 3-Diamond `D`-Escalator |
| **Pillar 2 (Double-`S`)** | $S(S(n)) = S(G(n))$ | `3, 7, 9, 23, 25, 29` | $3/8 = 37.5\%$ | `double_S_L_barrier`: $S^2(n) = L \implies n = L$ (blocks every $D$-parent of $n$) |
| **High-$v_2$ Seam** | $16 \mid (3n + \sigma(n))$ ($v_2 \ge 4$) | `5, 11, 21, 27` | $2/8 = 25.0\%$ | Zero depth-2 confluences; sole starting locus of all pure-$G$ `WWW` runs below $2 \times 10^6$ |

Thus **100%** of odd integers with $v_2(3n + \sigma(n)) \in \{2, 3\}$ ($3/4$ of $\mathbb{O}$) carry an exact depth-2 confluence, split evenly between Pillar 1 (`SG = GS`) and Pillar 2 (`SS = SG`).

### 2.2 Continued-Fraction Cycle Lower Bounds and Short-Cycle Census

Any finite draw trap $C \subset \mathbb{O} \setminus \{1\}$ contains a directed cycle $(n_0, \dots, n_{\ell-1})$ with $K = \sum_{i=0}^{\ell-1} v_2(3n_i + \varepsilon_i)$ obeying $1 = \frac{3^\ell}{2^K}\prod_{i=0}^{\ell-1}(1 + \frac{\varepsilon_i}{3n_i})$. Using high-precision continued-fraction convergents of $\log_2 3$:
- Any directed cycle with $n_{\min} \ge 10^6$ must have length $\ell \ge 665$ (convergent $1054/665$).
- Any directed cycle with $n_{\min} \ge 10^9$ (above Hartisch's verified range) must have length **$\ell \ge 31{,}867$** (convergent $50508/31867$).
- Any directed cycle with $n_{\min} \ge 10^{12}$ must have length **$\ell \ge 193{,}523$** (convergent $301994/190537$).
- Globally across all $\ell \le 5$: `[5, 7]` is the unique 2-cycle (`5 -> 1 ∈ L`), there are zero 3-cycles and zero 4-cycles, and there are six 5-cycles (all $n_{\min} \le 11$, each broken by $2$–$3$ $L$-exits). Across $[1, 200\text{k}]$ with retrograde horizon $10^7$, `100,000 / 100,000` odd starts certify (`52.71% W`, `max_rank = 93`), and across all $5 \times 10^6$ odd states $\le 10^7$ the longest pure-$G$ `W`-run has length $3$ (`0` runs of `WWWW`).

---

## 3. Unconditional Global Forced Descent, Escalator Reduction, and Seam Escape

### 3.1 Global Forced Descent With Zero Minimality Hypothesis (`AlthoferPureDW*`, `AlthoferForcedDescentCover.lean`)

Finite-depth local Zermelo forcing does **not** require a minimality ($< n_0$) hypothesis. On the minimal depth-4 cores $1024k + 387$ and $1024k + 637$ ($10$ internal nodes), Pillars 1 and 2 interlock to prove **unconditionally** for every valid Zermelo model $M$ and every $k \ge 0$:
$$
M(1024k + 387) = D \implies M(S(1024k + 387)) = D.
$$
*Mechanism:* Assuming $x \in D$ and $S(x) \in W$ gives $G(x) \in D$, hence $y = S(G(x)) \neq L$ and $G^2(x) \neq L$. Pillar 2 at $x$ ($387 \equiv 3 \pmod{32}$) equates $S^2(x) = S(G(x)) = y \neq L$, forcing $G(S(x)) = L$ and $G(y) = W$. Pillar 1 at $y$ ($109 \equiv 13 \pmod{32}$) applies `diamond_neL_W_forces_L` regardless of whether $y \in W$ or $y \in D$, forcing $G^2(y) = L$. Finally Pillar 2 at $G^2(x)$ ($871 \equiv 7 \pmod{32}$) has $S^2(G^2(x)) = G^2(y) = L$, so `double_S_L_barrier` forces $G^2(x) = L$, contradicting $G(x) \in D$.

Extending this to multi-step unconditional forced descent ($M(n) = D \implies \exists y < n \text{ odd},\, M(y) = D$, still with **zero** $< n_0$ assumption), Lean 4.36.0's pure kernel verifies:
- `AlthoferForcedDescentCover.lean`: **`19,592 / 65,536 = 2,449 / 8,192 = 29.8950% > 2/7`** (`2,334` disjoint progressions, $n \ge 2^{34}$);
- `AlthoferPureDGCover.lean`: **`7,430 / 65,536 = 3,715 / 32,768 = 11.3373%`** unconditional $M(n) = D \implies M(G(n)) = D$ (`1,532` progressions, $n \ge 2^{18}$);
- `AlthoferPureDWFastCover.lean`: **`4,798 / 65,536 = 2,399 / 32,768 = 7.3212%`** unconditional 1-step $M(n) = D \implies M(S(n)) = D$ (`1,456` progressions, $n \ge 2^{18}$).

### 3.2 Global Escalator Reduction and Backward $G^{-1}$ $L$-Waves (`AlthoferBackward.lean`)

Commuting escalators $2^m k \pm 1$ ride `three_diamond_D_escalator` along the `GS` diagonal ($\times 9/8$ per pair of steps) carrying the exact pair invariant $(x \in D \land S(x) \in W)$ until their trailing bits exhaust. By strong induction on $v_2(n \pm 1)$:
- **Theorem 2 (`AlthoferBackward.pureDW_non_escalator_implies_no_draws`).** *If unconditional Pure-DW ($x \in D \implies S(x) \in D$, zero minimality hypothesis) holds on every non-escalator odd integer $y \ge 3$ with $y \not\equiv \pm 1 \pmod{64}$, then $D = \emptyset$ globally.*
- **Backward $L$-Wave (`AlthoferBackward.minD_forces_S_Ginv_L`).** Whenever $n \ge 5$ is odd and $3 \nmid n$, $G^{-1}(n)$ exists as an odd predecessor $p < n$. Minimality $\operatorname{isMinD} M n$ forces $M(p) = W$ and hence **$M(S(p)) = L$**. Iterating to $(2, 9)$-adic classes (`AlthoferMod9.lean`) unlocks $G^{-2}(n) < n_0$ backward waves as well.

### 3.3 100% High-$v_2$ Seam Escape (`AlthoferSeam.lean`)

**Theorem 3 (`AlthoferSeam`, axioms `[propext, Quot.sound]` only).** *For every odd $n \ge 5$, $S^2(G(n)) < n$ (`S2_G_alt_lt`), so $\operatorname{isMinD} M n$ universally forces Mode-`DW` on $G(n)$ or $S(G(n))$ (`minD_forces_G_or_SG_DW`). Moreover, **100%** of the High-$v_2$ Seam (`5, 11, 21, 27 mod 32`) exits the Seam in one $G$-step:*
- $n \equiv 5, 27 \pmod{32} \implies G(n) \in \text{Pillar 2}$ ($7, 9 \pmod{16}$, exact $v_2 = 4$), forcing double Mode-`DW` (`seam_5_27_forces_double_DW`);
- $n \equiv 11, 21 \pmod{32} \implies G(n) \in \text{Pillar 1}$ ($1, 15 \pmod{16}$, $v_2 \ge 5$), forcing the `DW` dichotomy (`seam_11_21_forces_DW_dichotomy`);
- Two-step re-entry $G^2(n) \in \text{Seam}$ holds if and only if $n \equiv 5, 59 \pmod{64}$ (`G2_seam_reentry_iff`, density $1/32$).

This reduces the entire High-$v_2$ Seam to depth-$\le 2$ $G$-children completely independent of $v_2(3n \pm 1)$.

---

## 4. Pure-`Nat` Althöfer–Terras Transfer-Matrix Theorem and `> 60%` Cover

### 4.1 Pure-Kernel Branching Transfer-Matrix Contraction (`AlthoferTerras.lean`)

Adapting the classical stopping-time density method (Terras 1976; Everett 1977) to two-player Zermelo forcing, `AlthoferTerras.terras_exponential_decay_bound` (pure `[propext, Quot.sound]`, no `Classical.choice`) proves that any sound unconditional forced-frontier cover at modulus $2^M$ satisfying an exact integer Collatz–Wielandt spectral inequality $N < D$ implies $O((N/D)^t)$ exponential decay of un-excluded odd residue classes — i.e., **Density-1 exclusion of $\min(D)$**.

### 4.2 Complete Lean 4.36.0 Pure-Kernel Verification Suite (15 Modules, 199 `.lean` Files)

All 15 modules (`27,858` total structurally disjoint certificates across 199 `.lean` files, zero `sorry`, zero `native_decide`, pure `Init` only) verified with `EXIT=0`:

| # | Module | Key Kernel-Verified Theorems | Exact Verified Result | Axioms (`#print axioms`) |
|---|---|---|---|---|
| 1 | `AlthoferGame.lean` | `exact_commuting_iff`, `three_diamond_srow_rigidity`, `three_diamond_D_escalator`, `not_minD_128k*`, `not_minD_256k*` | Pillar 1 ($3/8$), 3-Diamond escalator, $5/64 = 7.8125\%$ direct $\min(D)$ exclusion | None / `[propext, Quot.sound]` |
| 2 | `AlthoferTrichotomy.lean` | `exact_SS_eq_SG_iff`, `diamond_neL_W_forces_L`, `double_S_L_barrier`, `grand_trichotomy` | Exact partition $3/8 \sqcup 3/8 \sqcup 2/8$ of $\mathbb{O}$ | None / `[propext, Quot.sound]` / Std 3 |
| 3 | `AlthoferCertChecker.lean` | `verifyCert_sound`, `coverTree_sound`, `countInRange_eq_coverCount`, `pureDWCoverTree_sound` | Sound computable `RefTree`/`CoverTree` checker + exact counting | `[propext]` / Std 3 |
| 4 | `AlthoferFastChecker.lean` | `checkRefFast_sound`, `verifyCertFast_sound`, `coverTreeFast_sound` | Bit-packed base-8 / base-$128^3$ $O(1)$ arithmetic verifier | `[propext, Quot.sound]` / Std 3 |
| 5 | `AlthoferPureDWCover.lean` (+ 4 parts) | `exact_excluded_residue_count`, `forced_descent_of_inCoverMod` | $680 / 16{,}384 = 4.1504\%$ unconditional Pure-DW ($n \ge 2^{16}$) | Std 3 |
| 6 | `AlthoferMinDCover.lean` (+ 12 parts) | `fullCover_verified`, `exact_excluded_residue_count`, `not_minD_of_inCoverMod` | $13{,}696 / 32{,}768 = 107/256 = 41.7969\%$ 2-adic $\min(D)$ exclusion ($2{,}370$ cls) | `[propext]` / Std 3 |
| 7 | `AlthoferBackward.lean` | `G_inv_exists`, `minD_forces_S_Ginv_L`, `pureDW_non_escalator_implies_no_draws`, `coverTree3_sound` | Backward $L$-waves, **global escalator reduction**, $(2,3)$-adic verifier | `[propext, Quot.sound]` / Std 3 |
| 8 | `AlthoferHalfCover.lean` (+ 24 parts) | `exact_excluded_odd_count`, `strictly_more_than_half`, `not_minD_of_inCoverMod6_half` | $24{,}650 / 49{,}152 = 50.1506\% > 1/2$ $(2,3)$-adic $\min(D)$ exclusion ($3{,}526$ cls) | Std 3 |
| 9 | `AlthoferTerras.lean` | `terrasTarget_pushforward_sum`, `terras_exact_one_step_contraction`, `terras_exponential_decay_bound` | Exact pure-`Nat` Terras exponential-decay theorem + unconditional fast verifiers | **`[propext, Quot.sound]`** / Std 3 |
| 10 | `AlthoferForcedDescentCover.lean` (+ 24 parts) | `exact_forced_descent_count`, `strictly_over_two_sevenths`, `forced_descent_of_inCoverMod` | **$19{,}592 / 65{,}536 = 29.8950\% > 2/7$** unconditional multi-step forced descent ($2{,}334$ cls, $n \ge 2^{34}$) | `[propext]` / Std 3 |
| 11 | `AlthoferPureDGCover.lean` (+ 24 parts) | `exact_certified_residue_count`, `forced_child_of_inCoverMod` | **$7{,}430 / 65{,}536 = 11.3373\%$** unconditional Pure-DG ($1{,}532$ cls, $n \ge 2^{18}$) | `[propext]` / Std 3 |
| 12 | `AlthoferPureDWFastCover.lean` (+ 24 parts) | `exact_certified_residue_count`, `forced_child_of_inCoverMod` | **$4{,}798 / 65{,}536 = 7.3212\%$** unconditional 1-step Pure-DW ($1{,}456$ cls, $n \ge 2^{18}$) | `[propext]` / Std 3 |
| 13 | `AlthoferSeam.lean` | `S2_G_alt_lt`, `minD_forces_G_or_SG_DW`, `G_seam_escapes_seam`, `seam_5_27_forces_double_DW`, `seam_11_21_forces_DW_dichotomy` | 100% High-$v_2$ Seam 1-step $G$-escape & depth-$\le 2$ Mode-`DW` forcing | **`[propext, Quot.sound]`** / Std 3 |
| 14 | `AlthoferMod9.lean` | `verifyCertFast9_sound`, `coverTree9_sound`, `countOddMod18_eq`, `not_minD_of_inCoverMod18` | Bit-packed $(2,9)$-adic verifier unlocking $G^{-2}(n) < n_0$ | Std 3 |
| 15 | `AlthoferSixtyCover.lean` (+ 72 parts) | `exact_excluded_odd_count`, `strictly_over_three_fifths`, `not_minD_of_inCoverMod18_sixty` | **$178{,}742 / 294{,}912 = 89{,}371 / 147{,}456 = 60.6086\% > 3/5$** ($16{,}416$ cls, $n \ge 9 \cdot 2^{17}$; $3 \mid n: 51.02\%$, $3 \nmid n: 65.40\%$) | Std 3 |

---

## 5. Deep Empirical PySAT Frontier and Exact Symbolic Crossing $M^* = 24$

Beyond the Lean-verified `60.61%` cover, preregistered C++ CDCL (`Cadical195` / `Glucose4`, zero timeouts) experiments on unbiased odd integers in $[10^{12}, 2 \cdot 10^{12}]$ map the deeper local-forcing frontier:

- **100/100 Extinction (`n = 100`):** Forward-only $\min(D)$ exclusion climbs monotonically: `E_fwd(4) = 30.25%`, `E_fwd(8) = 50.75%`, `E_fwd(12) = 65.00%`, `E_fwd(16) = 75.75%`, `E_fwd(24) = 92%`, `E_fwd(28) = 95%`, `E_fwd(32) = 97%` (`100%` of Pillars 1 and 2 eliminated, 3 Seam survivors), `E_fwd(34) = 99%`, **`E_fwd(36) = 100/100`** (and **`100/100` at `d = 34` bidirectional**).
- **Zero High-$v_2$ Shield:** On $60$ fresh Seam integers ($10^{12}$ scale), `v_2 = 4` (`5, 27 mod 32`) reaches `100%` exclusion by `d = 32`, `v_2 = 5` (`11, 53 mod 64`) reaches `100%`, and extreme `v_2 >= 10` (`341, 683 mod 1024`) reaches `95%`.
- **Multi-Step Forced-Frontier Crossing ($< 1.000$):** While 1-step `inf_phi(32) = 1.0782` plateaus above $1$, multi-step unconditional forced frontiers $\psi_4(x, \theta)$ (zero $< n_0$!) cross $< 1.000$ at `d = 12` (`0.9793`) and drop to **`0.6784`** at `d = 20` (with every residue mod $16$ strictly below $1$).
- **Exact Symbolic Bit-Budget Crossing ($M^* = 24$):** Uniform exact transfer matrices at $M = 10..16$ confirm a tiny Markov shift (`+0.036..+0.054` above the i.i.d. mean). Exact symbolic bit-budget evaluation ($\Delta = 0$, $256$ unbiased residues per $M$, `0%` capped, `10/10` concrete controls) crosses $1.000$ at **`M* = 24` (`0.9909 ± 0.0818`)** and drops to **`0.8246 ± 0.0782` at `M = 28`** (`95% CI = [0.746, 0.903]`, clearing the $+0.05$ Markov shift by $> 0.12$).

## 6. Open Frontier

1. **Machine-Checked Density-1 Theorem:** Constructing an adaptive variable-depth unconditional forced-frontier cover ($m = 12..28$, splitting only stubborn residues beyond $m = 20$) and feeding its exact integer Collatz–Wielandt matrix into `AlthoferTerras.terras_exponential_decay_bound` would yield a pure-kernel Lean 4 Density-1 theorem for $\min(D)$ exclusion.
2. **Global $D = \emptyset$ Barrier:** Even a Density-1 theorem leaves a measure-zero exceptional set. By `AlthoferBackward.pureDW_non_escalator_implies_no_draws`, settling $D = \emptyset$ globally reduces to proving unconditional Pure-DW on all non-escalator odd integers $y \not\equiv \pm 1 \pmod{64}$ — an orbit-hitting or global potential barrier of genuine Collatz difficulty.
