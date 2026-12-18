# THE ELEMENTS OF GNOMON
## An Axiomatic Treatise, Unified Theory, Analytics Playbook, and Public Repository Guide

**Date:** 17 December 2026 · **Authors:** LocalSymmetry / Gnomon  
**Companion Public Documents:** [README.md](README.md) · [NOVELTY_AND_PRIOR_ART.md](NOVELTY_AND_PRIOR_ART.md)

### Published Preprint Index (`preprints/`)

| # | Preprint | Primary Books | Lean 4 Verification |
|---|---|---|---|
| 1 | [operator-quotient-gauge-quantization](preprints/operator-quotient-gauge-quantization/) | Book V | **33 Lean 4.33.0 + Mathlib theorems** (`OperatorQuotientQuant/Extras/V2.lean`, `2,174` L, `EXIT=0`, Std 3 axioms: `Q.2`, `L1`, `Q.3`/`Q.8` Balanced-Hadamard & GMD, `Q.9` cubic DeltaNet horizon, Mechanisms 1–5) + `Qwen3-4B` weight/KV ablations & `Qwen3.8-27B` audit |
| 2 | [gauge-calibrated-kv-compaction](preprints/gauge-calibrated-kv-compaction/) | Book V | **9 Lean 4.33.0 + Mathlib declarations** (`MomentMatchedAttention.lean`, `MMA.2`/`MMA.2b`, `EXIT=0`, Std 3 axioms) + arXiv-ready Paper 2 (`GPT-2`/`Pythia-160M`/`Qwen3-4B` WT103 & QuALITY record) |
| 3 | [neural-signal-discovery-and-info-theory](preprints/neural-signal-discovery-and-info-theory/) | Books IV–V | **27 Lean 4.33.0 + Mathlib theorems** (`EquivariantNullspace`, `GraphCutContrast`, `TargetErasureDistance`, `EXIT=0`, Std 3 axioms) + arXiv-ready Paper 1 (`N = 96` PhysioNet EEG confirmation) + full ML info-theory treatises |
| 4 | [weight-space-programming-and-iwsp](preprints/weight-space-programming-and-iwsp/) | Books II–V | Circuit Engineering Guide v2.2, WSP field guide, admissible-input `iWSP` recovery & Farkas minimax decoder + field replay (linking Lean proofs in `nonlinear-kernels`, `legal-probes`, `stable-dilworth-target-distance`) |
| 5 | [odd-characteristic-plane-distance](preprints/odd-characteristic-plane-distance/) | Book VII | **End-to-end Part A Lean 4.33.0 + Mathlib stack** (`TwoSignsCore/Geometry/Syzygy/Distance.lean`, `6,675` L, `EXIT=0`, Std 3 axioms: `plane_dual_min_weight_exact`, `plane_dual_two_symbols`) + `arxiv-2601.12451.R2.H1.lean` (`OMA.solution : H1`) + refereed Part B & `AllFlats.md` |
| 6 | [single-leaf-erc](preprints/single-leaf-erc/) | Book VI-B | `OrdinaryIsolatedMark.lean` (`3,381` L pure Lean 4.36.0 end-to-end graph ERC proof!) + `ConsecutiveClosureAudit.lean` |
| 7 | [althofer-two-player-3n1](preprints/althofer-two-player-3n1/) | Book IX | 15 pure-`Init` Lean 4.36.0 modules (`199` `.lean` files, `60.61%` cover, `29.90%` descent, `AlthoferTerras`, `AlthoferSeam`) |
| 8 | [stable-dilworth-target-distance](preprints/stable-dilworth-target-distance/) | Books III–V | `Recovery.lean` (11 axiom-free Lean 4.36.0 theorems) + `Superposition.lean` (17 Lean 4.33.0 + Mathlib theorems) + `MAX-CUT` NP-hardness dichotomy |
| 9 | [switching-reconstruction-4divn](preprints/switching-reconstruction-4divn/) | Book VII | `Deck.lean` (56 decls), `SwitchingMasks.lean` (28 decls), `opg-switching-reconstruction-conjecture.R3.H2.R1.lean` |
| 10 | [erc-real-kernels-and-box2a](preprints/erc-real-kernels-and-box2a/) | Books I & VI-A | `BlocksCriterion.lean` (`3,450` L), `BlocksOrbitRigidity.lean` (`4,951` L), `Transfer/Cuts/Coupled/Orbit/Conditional/MarkedCard.lean` + refereed Box 1 high-core & common-bidegree papers |
| 11 | [f97-cubics-and-koalabear-lemmas](preprints/f97-cubics-and-koalabear-lemmas/) | Books VII–VIII | `Five.lean`, `Count.lean`, `IntegerIncidence.lean`, `FilteredMinors.lean`, `Koala7078_Bridge511To4099Cert.lean`, `arxiv-2601.12451.R2.lean`, `LeanCerts_L_gct_199*.lean`, `Lgct199_Branch1Core.lean` |
| 12 | [legal-probes](preprints/legal-probes/) | Books II–III | `Price.lean` (Dilworth partition price) |
| 13 | [nonlinear-kernels](preprints/nonlinear-kernels/) | Books II–III | `Kernels.lean`, `Budget.lean`, `Signs.lean` |
| 14 | [alternating-columns](preprints/alternating-columns/) | Book I | `Propagation.lean` (15 decls) |
| 15 | [movable-isolates](preprints/movable-isolates/) | Book I | `BlankLift.lean` |
| 16 | [invisible-tensors](preprints/invisible-tensors/) | Book I | `Filtered.lean` |
| 17 | [three-vertex-types](preprints/three-vertex-types/) | Book VI-B | 11 Lean 4.33.0 + Mathlib modules |
| 18 | [promptable-invariants](preprints/promptable-invariants/) | Books I–II | Interactive lab, moments & indexed triple geometry |
| 19 | [edge-reconstruction-rank-three](preprints/edge-reconstruction-rank-three/) | Book VI | 197 pure-`Init` Lean 4.33.0 declarations |

> **Editorial Note (Updated 18 December 2026):** `TwoSigns` Part A (the unconditional odd-characteristic plane dual-code minimum weight $d(\mathcal{C}_1(2, q)^\perp) = 2q - (q - p)/(p - 1)$ and two-symbol theorem at $q \ge p^2$) is now **machine-verified end-to-end in Lean `v4.33.0` + Mathlib** (`6,675` lines across `TwoSignsCore.lean`, `TwoSignsGeometry.lean`, `TwoSignsSyzygy.lean`, `TwoSignsDistance.lean`; `0` `sorryAx`, `[propext, Classical.choice, Quot.sound]`) in [odd-characteristic-plane-distance](preprints/odd-characteristic-plane-distance/) alongside Lean-verified `OMA.solution : H1` and refereed `TwoSigns.md` Part B & `AllFlats.md`. ERC Drafts `#24–#25` (`BOX1_SIGNED_CORES`, `COMMON_FDS_FALSIFIER`) passed independent hostile referee audits (`SOUND AFTER STATED FIXES`) and are published in [erc-real-kernels-and-box2a](preprints/erc-real-kernels-and-box2a/). See [NOVELTY_AND_PRIOR_ART.md](NOVELTY_AND_PRIOR_ART.md) for explicit prior-art credits and non-claims.

---

## PROLEGOMENA — Definitions, Common Notions, and Verification Tiers

Across graph reconstruction, coding theory, neural activations, relational databases, EEG montages, KV-cache compaction, and arithmetic dynamics, Gnomon discovered that **all of these problems are instances of one single mathematical object**: recovering a target function after a structured loss of information, subject to legality constraints, symmetry/nuisance quotients, finite corruptions, and conditioning noise.

### Definitions (The Seven-Tuple Primitive)

An **Observation System** is a 7-tuple
$$\mathfrak{G} = (\mathcal{A}, M, T, \mathcal{W}, \mathcal{N}, \mathcal{F}, \mathcal{L})$$
where:
1. **Admissible Universe ($\mathcal{A}$):** The set of legal states (simple graphs on $n$ vertices, integer contingency tables, signed hypercubes $\{\pm 1\}^d$, polynomial codewords, clinical claims, EEG potentials).
2. **Observation Map ($M : \mathcal{A} \to \mathcal{Y}$):** The lossy projection retained by the channel (edge-deletion deck $D$, vertex-switching deck $L$, SQL `GROUP BY` / `COALESCE` rollup, neural activation layer $\phi(w \cdot x)$, Reed–Solomon evaluation, or marginal filter $E_i$).
   - Its **equivalence fiber** is $E_M = \{(x, y) \in \mathcal{A}^2 : M(x) = M(y)\}$.
   - On a linear/signed ambient space $K^{\mathcal{A}}$, its **deletion/observation kernel** is $\ker M$.
3. **Target Query ($T : \mathcal{A} \to \mathcal{Z}$):** What we actually need to reconstruct or predict (graph isomorphism class, specific moment $\ell^\top x$, clinical attribution, latent contrast, codeword list). Its equivalence relation is $E_T = \{(x, y) : T(x) = T(y)\}$.
4. **Legal Probe Catalog ($\mathcal{W} = \{W_j\}_{j \in J}$):** The admissible families of additional measurements or multipliers allowed by the domain (unrestricted coordinate masks, unlabeled card invariants below edge-degree $m$, pre-pooling bilinear joins, fixed activation families $g_j(x)\phi(w \cdot x)$, bipolar EEG edges, or polynomial germs).
5. **Nuisance / Symmetry Action ($\mathcal{N}$):** A group or semigroup acting on $\mathcal{A}$ whose orbits must remain invisible to the decision (vertex relabeling $S_n$, `"please"` text prefix, 1-pixel image shift, sensor DC offset $b$, spurious shortcut $S$). Its equivalence is $E_N$.
6. **Fault & Noise Model ($\mathcal{F}$):** Adversarially corrupted ($e$ substitutions, $a$ erasures, combined erasure budget $s = 2e + a$) and/or stochastic noise ($\xi \sim \mathcal{N}(0, \Sigma)$ or bounded $\ell_\infty$ error $\eta$).
7. **Confirmation Law ($\mathcal{L}$):** The out-of-sample protocol separating exploratory discovery from verified certification on untouched deployment units.

---

### The Five Common Notions (First Laws of Missing Information)

- **CN1 (Fiber-Kernel Principle & First-Loss Breakpoint):** Exact recovery of $T$ from $M$ on $\mathcal{A}$ holds if and only if $E_M \subseteq E_T$ (linearly: $\ker A \cap \{\Phi(x) - \Phi(y) : T(x) \ne T(y)\} = \varnothing$). In any pipeline $M = M_L \circ \cdots \circ M_1$, failure occurs at a unique earliest **First-Loss Breakpoint** $i_*$. **No post-pooling nonlinearity, deep head, or statistical trick can recover information destroyed at $i_*$.**
- **CN2 (Two-Fiber Tension & The Shift Paradox):** Every representation sits inside the sandwich
  $$E_N \subseteq E_M \subseteq E_T.$$
  Missing $E_M \subseteq E_T$ is **blindness** ($\mathcal{B} = E_M \setminus E_T$); violating $E_N \subseteq E_M$ is **nuisance leakage** ($\mathcal{L} = E_N \setminus E_M$). Adding features that shrink $\mathcal{B}$ while expanding $\mathcal{L}$ can *catastrophically worsen* shifted generalization (verified live on TREC, Banking77, and MNIST).
- **CN3 (Support Floors & The Linear-vs-Realizability Chasm):** Nonzero elements of a deletion kernel obey rigid minimum support floors ($2^t$, $5\cdot 2^{t-2}$, $3\cdot 2^{t-1}$, $(d!)^k$). Yet **linear signed kernels are vastly larger than realizable single-object or two-orbit collisions** (e.g., $\dim 315$ on $P_4 \sqcup P_5$, $N = 6{,}328$ common-FDS linear falsifiers in ERC Box 2A, uniform-mixture cycle LPs at `126.53` in $\mathbb{F}_{97}$ cubics). Closing hard combinatorial problems requires bridging from linear annihilation to **realizability / few-orbit / higher-order lifting**.
- **CN4 (Legal-vs-Free Masks & Stable Dilworth Conditioning):** Unrestricted coordinate masks obey exact matroid union; domain-legal probes obey supermodular Dilworth truncation (on essential catalogs) or strictly tighter fractional/LP bounds (on non-essential catalogs). Operating at the bare algebraic floor ($r_{\min} = 0$) hits a Cauchy infinite-variance blowup (`15,930×` noise amplification on `even30.json`); **statistical stability** costs exact local surplus $+p$ on every active private cut ($r_{\min} \ge 2$ for finite variance: `30 → 35 → 40`), refined target-by-target to the **Saturated-Core Critical Exponent** $q_*(b; \ell) = d_\ell(A_b)$.
- **CN5 (Verification-Tier & Four-Certificate Discipline):** Never confuse paper proofs with machine proofs, sanity checks with proof confirmations, or seen diagnostics with untouched replications. Every claim in these *Elements* carries an explicit badge:
  - **`[T1: LEAN]`** — Machine-checked in Lean 4 (`4.33.0`, `4.33.1`, or `4.36.0`), zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` or axiom-free.
  - **`[T2: REFEREED]`** — Complete paper proof audited `SOUND` by clean-context hostile referee(s).
  - **`[T3: DRAFT]`** — Unrefereed paper proof (usually with exact finite computational checks), awaiting independent referee audit.
  - **`[T4: EXACT-FINITE]`** — Exact arithmetic, integer-determinant, SAT/UNSAT, LP, or exhaustive census certificate on finite parameters.
  - **`[T5: EMPIRICAL]`** — Preregistered experiment with stated controls and untouched split (failures reported beside wins).
  - **`[T0: FALSIFIED]`** — Disproved, retracted, or negative-controlled hypothesis — preserved permanently to prevent repeated dead ends.

---

### Master Architecture & Dependency DAG of the Ten Books

```mermaid
flowchart TD
    B0["PROLEGOMENA: Observation System G = (A, M, T, W, N, F, L) & Common Notions CN1-CN5"]
    B1["BOOK I: Filtered Tensors, Deletion Kernels, Support Floors & Realizability (Filtered.lean, BlocksCriterion.lean, Propagation.lean)"]
    B2["BOOK II: Nonlinear Activation Kernels, Weak ReLU & Complementary Probes (Kernels.lean, Signs.lean, Recovery.lean)"]
    B3["BOOK III: Matroid Budgets, Legal Multipliers & Stable Dilworth Conditioning (Budget.lean, Price.lean, Superposition.lean, q_*)"]
    B4["BOOK IV: Relational Data Modeling, Nuisance Geometry & Useful Analytics (Four-Certificate Engine, EEGMMIDB, Clinical/ETL)"]
    B5["BOOK V: Neural Signal Discovery & Circuit Construction (Six Geometries, Riccati ODE, SwiGLU Leap, Shortcut Rescue, MMA, Safe Attn)"]
    B6["BOOK VI: Graph Edge Reconstruction - Single-Leaf & General ERC (OrdinaryIsolatedMark.lean, Regime 1 100% Closed, Boxes 1-2)"]
    B7["BOOK VII: Switching Reconstruction, Cylinder Codes & Symmetric Varieties (Deck.lean, SwitchingMasks.lean, R3.H2.R1, R2, L-gct-199)"]
    B8["BOOK VIII: Coding Theory, Proximity Gaps & KoalaBear / F97 Campaigns (Five.lean, Theorem A1, OpenLemmaBPP, K5-K7 Cliques)"]
    B9["BOOK IX: Arithmetic Dynamics, Puzzles & Negative Controls (Althofer 15 Lean Mods, Stochastic Collatz, GemFinder, ARX Kill-Switch)"]
    B10["BOOK X: Missing Gaps, Hidden Cross-Pollinations & High-Leverage Extensions"]

    B0 --> B1
    B0 --> B2
    B1 --> B3
    B2 --> B3
    B1 --> B6
    B3 --> B6
    B1 --> B7
    B2 --> B7
    B3 --> B7
    B1 --> B8
    B3 --> B8
    B2 --> B4
    B3 --> B4
    B2 --> B5
    B3 --> B5
    B4 --> B5
    B1 --> B9
    B3 --> B9
    B4 --> B10
    B5 --> B10
    B6 --> B10
    B7 --> B10
    B8 --> B10
    B9 --> B10
```

---

## BOOK I — Foundations of Missing Information, Filtered Tensors & Deletion Kernels

Book I establishes the linear-algebraic and combinatorial bedrock shared by every downstream book: what survives a filtered observation, how small a silent witness can be, and where linear kernels diverge from realizable orbits.

### 1. Fibers, Prompt Dimension & Minimax Error
- **Prop. I.1 (Linear Fiber Criterion & First-Loss Breakpoint) `[T2]`:** A decoder exists on $A\Phi(x)$ iff $\ker A \cap \{\Phi(x) - \Phi(y) : T(x) \ne T(y)\} = \varnothing$. In any composite pipeline $M_L \circ \cdots \circ M_1$, non-recoverability has a unique earliest witness step $i_*$. *(Sources: `2026-12-13_gnomon-moment-geometry`, `2026-12-17_signal-theory-data-modeling` R1 §1.2.)*
- **Prop. I.2 (Minimax Fiber Radius vs. ReLU Prompt Dimension) `[T2/T3]`:** Over unrestricted predictors, the optimal worst-case absolute error is $\frac{1}{2}\max_y(U(y) - L(y))$, attained at the fiber midpoint $(L(y) + U(y))/2$. Representing all exactly recoverable $[-1,1]$-valued tasks across $D$ connected observation components via a single fixed finite ReLU network requires **exact minimum $d = D$ real prompt coordinates** (`gnomon-evidence` Thms 1–2).
- **Prop. I.3 (Prompt-Dimension Cost Hierarchy on Box Families) `[T3]`:** On Minkowski-interpolating simplices and box families $B(x) = \prod_i [x_i, x_i + \lambda(s - x_i)]$ (`2026-12-14_gnomon-theory-24h`, `gnomon-hub-24h`):
  - Free prompt dimension is $1$, but affine-piece count scales as $N_d = \Theta_{q,d}(\lambda^{-(q-d)})$ (exact planar $N_1 = \lceil \frac{\pi}{4\arcsin(\lambda/2)} - \frac{1}{2}\rceil$).
  - Affine prompt dimension is $d_{\mathrm{aff}} = \min_{B \in \mathcal{M}} \mathop{\mathrm{rank}}\nolimits B = \Theta_\lambda(\log q)$ (first saving iff $\lambda^2 \lfloor q^2/4 \rfloor \ge 1$).
  - Continuous prompt dimension (`STRICT.md`, `PLANAR.md`) for $k = \lceil 1/\lambda \rceil - 1$ jumps sharply at $k(k+1)\lambda^2 = 1$ ($\min(q, 2k)$ vs $\min(q, 2k+1)$), with Lipschitz blowup $K_2 = \Theta(1 + q(1-\lambda)/(2\lambda^2 - 1))$. On correlated polytopes $K$ with common class slopes, one coordinate drops iff $\partial(K - K) \cap R \ne \varnothing$ (Borsuk–Ulam, `Chords.md`).

### 2. The Filtered Tensor Theorem (Central Spine)
- **Prop. I.4 (Filtered Tensor Decomposition & Exact Support Distance) `[T1: LEAN]`:** For finite sets $X, Y$, arbitrary field $K$, grade-indexed test spaces $E_i \subseteq K^X, F_j \subseteq K^Y$, one-sided silent spaces $U_i = (\bigcup_{a<i} E_a)^\perp$, $V_j = (\bigcup_{b<j} F_b)^\perp$, and hidden tensors $\mathcal{K}_t = \{M : \forall i+j < t,\, F_j^\top M^\top E_i = 0\}$:
  $$\mathcal{K}_t = \sum_{i+j=t,\, i,j \ge 0} U_i \otimes V_j, \qquad d(\mathcal{K}_t) = \min_{0 \le i \le t} d(U_i)\,d(V_{t-i}).$$
  *(Lean 4.33.0: `Filtered.lean` — `Gnomon.{hidden_iff_sum, decomposition, product_witness, distance_formula}`; public preprint `preprints/invisible-tensors`.)*
- **Prop. I.5 (Weighted Legal-Relation Bound & Terminal Rank-1 Rigidity) `[T1: LEAN]`:**
  1. For any legal support relation $R \subseteq X \times Y$ with column slices $R_y$, every nonzero $M \in \mathcal{K}_t$ supported on $R$ satisfies $|\mathop{\mathrm{supp}}\nolimits M| \ge \min_{i+j=t} \min_{0 \ne v \in V_j} \sum_{y \in \mathop{\mathrm{supp}}\nolimits v} d(U_i \cap K^{R_y})$ (`Gnomon.weighted_bound`).
  2. At the top combined layer $a + b$, if $d(U_a) \ge m > 0$, $d(V_b) \ge n$, and $|\mathop{\mathrm{supp}}\nolimits M| \le mn$, then $M = u \otimes v$ has **rank 1** (`Gnomon.top_layer`, `Gnomon.rigid_top`).
- **Prop. I.6 (Transitive Two-Orbit Coupling Rigidity) `[T3]`:** For a group $G$ acting transitively on $X, Y$ and two distinct orbits $P_+, P_- \subseteq X \times Y$ of row degrees $k_+, k_-$, the Markov difference $T = T_+ - T_-$ obeys $\mathop{\mathrm{rank}}\nolimits(T) \ge \frac{|Y|}{4}(\frac{1}{k_+} + \frac{1}{k_-})$, with equality iff every connected component of $P_+ \cup P_-$ is a balanced complete bipartite graph whose sign matrix is rank-1 (`Theory.md` §3).

### 3. Deletion Kernels, Support Gaps, Replacement Tensors & Realizability
- **Prop. I.7 (Boolean Support-Gap Hierarchy) `[T1/T3]`:** Nonzero signed functions annihilated by level-$(t-1)$ deletions satisfy $|\mathop{\mathrm{supp}}\nolimits(f)| \ge 2^t$, with equality uniquely at a signed switching cube (`Deck.lean`, `SwitchingMasks.lean` `[T1]`). Beyond $2^t$ (`Structure.md` `[T3]`):
  - $|\mathop{\mathrm{supp}}\nolimits| < 5 \cdot 2^{t-2}$ forces an alternating switching cube; equality $5 \cdot 2^{t-2}$ is completely classified.
  - $|\mathop{\mathrm{supp}}\nolimits| < 3 \cdot 2^{t-1}$ forces uniform-per-sign structure (also `Switching.md` §6, `Gap.md`).
  - **Equivariant Minimum Rigidity (`Symmetry.md` `[T3]`):** If $G$ has $\le 1$ nontrivial $\{\pm 1\}$ character, attaining $|\mathop{\mathrm{supp}}\nolimits M| = D_t$ forces rank 1 (and any odd stabilizer element rules out equality).
- **Prop. I.8 (Two-Blank Transposition Criterion & M1 Slot-Group Coloring) `[T1: LEAN]`:**
  1. A silent array has no double blanks at $(x, y)$ iff $(x\ y)$ negates $f$, forcing $f \in \mathop{\mathrm{im}}\nolimits(\bigotimes_D \bigwedge^{|D|} V \to V^{\otimes X})$ (`Propagation.lean`, 15 Lean 4.33.0 theorems; `preprints/alternating-columns`).
  2. **Universal M1 Equivalence (`BlocksCriterion.lean`, 3,450 lines pure Lean 4.36.0 `[T1]`):** Over any `LinOrdCommRing R`, for $n$ slots in $n + k$ positions, slot group $H \le S_n$, character $\chi$, twist $\psi = \chi\mathop{\mathrm{sgn}}\nolimits$:
     $$(\exists F \ne 0,\ \text{ErasureZero } F \land \text{Equivariant } H\,\chi\,F) \iff (\exists c : \mathrm{Fin}\,n \to \mathrm{Fin}\,k,\ H_c \subseteq \ker\psi).$$
  3. **Even-Width Orbit Rigidity (`BlocksOrbitRigidity.lean`, 4,951 lines pure Lean 4.36.0 `[T1]`):** For $r \ge 3$ blocks of even width $b \ge 2$, a single positive $G$-orbit forces $k \ge r$ (far stronger than the linear bound $r \le \binom{k+b-1}{b}$!), and at $k = r$ forces a canonical $G$-invariant $(b+1)$-bin partition with $F(f) = \mathop{\mathrm{sgn}}\nolimits(g)F(f_0)$.
  4. **One-Hub Unordered-Branch Threshold (`gnomon-blocks-referee`, `Threshold.md` `[T2]`):** For $b \ge 3$ even and $r \ge \max(6, 2b-1)$, single-orbit realizability requires **$k \ge r + b - 2$** (sharp; vs linear $r \le (b-1)\binom{k+1}{b}$).
- **Prop. I.9 (Boundary Gluing, Color Moves & Two-Channel Observability) `[T1/T3]`:**
  - Boundary gluings along a marked $r$-boundary are parametrized by double cosets $B \backslash G / A$; equal branch-cut decks force coupled tails into $(W^{\otimes r})^B$ (`Gluing.md`; line factorization & $m^n$ support injection verified in `Transfer.lean` `[T1]`).
  - **Color-Move Dominance (`Orbit.lean` `[T1]`):** Nonzero kernel under fixed color counts $c_s$ and allowed moves $s \to t$ exists iff $c_s \le c_t$ for every allowed move.
  - **Two-Channel Aggregate Observability (`Coupled.lean` `[T1]` + `Observability.md` `[T3]`):** Combining tag releases $R_i$ and symbol damage $D$ ($\dim \ker L = k$, total tags $A$, max $m$) determines all marginals below $A + m$ (indexed, $k \ge 1$) or $A + \max(m, \lceil A/(k-1)\rceil)$ (unordered bags, $k \ge 2$; linear-time inverse `Coupled.binaryBag` at $k = 1$).
- **Prop. I.10 (Two-Orbit Factor, Doubled Graph Support & Linear-vs-Realizable Separation) `[T3]`:**
  - *Two-Orbit Factor Theorem (`Factor.md`):* A signed $t$-subset trade ($t \ge 3$), transitive on each sign, with $|S| < 2^{t+1}$ peels into $(e_0 - e_1)^{\otimes (t-r)} \otimes h$ with $0 \le r \le 4$ (sharp at $r = 4$, 24 states).
  - *Doubled Graph Support (`Graphs.md`):* On isolate-free graphs with $m \ge 4$ edges and equal degree histogram, a two-orbit trade has $|\mathop{\mathrm{supp}}\nolimits| \ge 2^{m+1}$ (sharp cutoff $m = 4$).
  - *Tree & Two-Path Separation (`Trees.md`, `TwoPaths.md`, `Transfer.md`):* Among single trees, only $P_4$ has a nonzero labeled deletion kernel. On $P_p \sqcup P_q$, a two-orbit realizable weight exists **iff $p = q = 4$**, even though the linear kernel has **$\dim 315$** on $P_4 \sqcup P_5$ and **$\dim 11$** on $P_4 \sqcup P_8$!

---

## BOOK II — Nonlinear Activation Kernels & Complementary Probe Theory (iWSP Core)

Book II classifies *exactly* what every standard neural activation function sees and hides on finite inputs and continuous symmetric distributions, and builds optimal error-correcting probe circuits.

### 1. Exact Classification of Activation Kernels
- **Prop. II.1 (Complete Activation Kernel Table) `[T1: LEAN]`:** For finite evaluation vectors $\{v_x\}$ with aggregated masses $t_v$, moments $M_j = \sum t_v v^{\otimes j}$, antipodal sums/differences $P_v = t_v + t_{-v}$, $D_v = t_v - t_{-v}$, and unoriented line sums $R_L = \sum_{v \in L} \|v\| t_v$, `Kernels.lean` (17 Lean 4.33.0 theorems; `preprints/nonlinear-kernels`) machine-proves the exact annihilation kernel $K_\phi = \{T : \sum T_x \phi(w \cdot v_x) = 0\ \forall w\}$ for every major nonlinearity:

| Activation Family $\phi$ | Exact Kernel $K_\phi$ (Lean `Kernels.lean`) | Span Rank on $\{\pm 1\}^6$ (of 64) | Missing Modes on $\{\pm 1\}^6$ |
|---|---|---:|---|
| Linear (identity) | $M_1 = 0$ | **6** | All non-singletons (58) |
| $\vert \cdot\vert $, $\cos$ | $R_L = 0$ / ($P_v = 0, t_0 = 0$) | **32** | All odd modes (32) |
| $\tanh$, $\sin$ | $D_v = 0$ (`tanh_kernel`) | **32** | All even modes (32) |
| Sigmoid $\sigma$ | $D_v = 0, M_0 = 0$ (`sigmoid_kernel`) | **33** | Non-constant even modes (31) |
| **ReLU, Weak ReLU $\phi_\varepsilon$, SiLU, GELU, Softplus** | $P_v = 0, M_1 = 0$ (+ $t_0 = 0$ softplus; `weak_kernel`, `silu_kernel`, `gelu_kernel`, `softplus_kernel`) | **38** | **All 20 triples + 6 quintuples (26 odd $\ge 3$)** |
| **SwiGLU, GEGLU** (unbiased independent factor) | $D_v = 0, M_2 = 0$ (`swiglu_kernel`, `geglu_kernel`) | **48** | Constant-free even $\ge 4$ (16) |
| **ReLU + bias**, **SiLU + SwiGLU**, **SiLU + Sigmoid**, **ELU**, **exp / Softmax** | $t_v = 0$ ($v \ne 0$; `sigmoid_silu`, `fixed_complement`, `elu_kernel`, `exp_kernel`, `softmax_kernel`) | **64** | **None (full rank)** |

- **Prop. II.2 (Real Analytic Moment Kernel & Continuous Odd-Part Parity Blindness) `[T1/T2]`:**
  1. For real analytic $\phi$, $T \in K_\phi \iff \forall n,\ \phi^{(n)}(0) \ne 0 \Rightarrow M_n = 0$ (`Kernels.lean:analytic_kernel` `[T1]`).
  2. Over **continuous symmetric** distributions $X \overset{d}{=} -X$, every unbiased even-plus-linear activation ($\phi(z) - \phi(-z) = az$: ReLU, SiLU, GELU, softplus) is **identically orthogonal to every odd linear-orthogonal function** (`SIGNAL_THEORY_DATA_MODELING.md` Thm 4.4 `[T2]`), causing **global zero gradients everywhere** (`NEURAL_SIGNAL_DISCOVERY_THEORY.md` Thm 2.1 `[T2]`).
- **Prop. II.3 (Complementary Multiplier Residual Formula) `[T1: LEAN]`:** Adding multipliers $g_1, \dots, g_m$ to an unbiased SiLU base leaves exact nullity $|U| - \mathop{\mathrm{rank}}\nolimits([v;\, g_1(v)v;\, \dots;\, g_m(v)v]_{v \in U})$ on the antipodal-invariant set $U = \{v : g_j(v) = g_j(-v)\,\forall j\}$ (`Kernels.lean:complementary`, `odd_kernel`).

### 2. Weak ReLU, Optimal Parity Gains, Hinge Sweeps & Exact Decoders
- **Prop. II.4 (Moment-to-Threshold Identity & Sharp Single-Gate Correlation) `[T2]`:**
  1. If $M_0 = M_1 = 0$, then $\sum_x T_x z_x^r = r(r-1)\int b^{r-2} H(b)\,db$ ($r \ge 2$) for $H(b) = \sum_x T_x (w \cdot v_x - b)_+$, guaranteeing a concrete threshold witness (`Nonlinear-kernels.md` §2).
  2. For uniform signs $x \in \{\pm 1\}^d$, target parity $\chi_A$ ($|A| = k \ge 2$), and weak ReLU $\phi_\varepsilon(z) = (1-\varepsilon)z + \varepsilon z_+$:
     $$\sup_{\|w\|_2 \le 1,\, b \in \mathbb{R}} |\mathbb{E}[\chi_A(x)\phi_\varepsilon(w \cdot x + b)]| = \frac{\varepsilon}{2^{k-1}\sqrt{k}}\binom{k-2}{\lfloor(k-2)/2\rfloor},$$
     attained at $w_i = 1/\sqrt{k}$ on $A$, $b = 0$ ($k$ even) or $1/\sqrt{k}$ ($k$ odd) (`Nonlinear-kernels.md` §4).
  3. **Exact Knot-Interior Hinge Sweep (`SIGNAL_THEORY_DATA_MODELING.md` Thm 4.7 `[T2]`):** The standardized projected score $S(t) = |r^\top P h(t)| / \|P h(t)\|_2$ can peak strictly *between* data knots at the closed-form rational point $t_* = (\beta a - \alpha b)/(\beta b - \alpha c)$.
- **Prop. II.5 (Optimal 18-Mask Single-Mode Code vs. Mixture Failure) `[T1/T2]`:**
  1. On $\{\pm 1\}^{12}$ under weak ReLU ($\varepsilon = 0.01, b = 1$), a single unknown mode $\alpha\chi_A$ is decoded cleanly in 13 sign queries and with **1 arbitrary sign flip** in **18 queries** via a $[18, 13, 3]_2$ linear code — sharp by sphere packing $8192(m+1) \le 2^m \Rightarrow m \ge 18$ (`Signs.lean` `[T1]`).
  2. **Mixture Obstruction (`SIGNAL_THEORY_DATA_MODELING.md` Thm 4.6 `[T2]`):** Sign-only codes fail completely on two-mode superpositions ($F = \chi_A + \frac{1}{2}\chi_B \Rightarrow \mathop{\mathrm{sign}}\nolimits(F) \equiv \chi_A$ across all 4,096 directions!). Amplitude OMP succeeds whenever $\beta_{\min} > (2k-1)\mu \beta_{\max} + 2\tau$.
- **Prop. II.6 (Axiom-Free Max–Min Two-Error Decoder & Closed-Form Ternary Minimax Risk) `[T1/T2]`:**
  1. `Recovery.lean` (`Gnomon-iWSP-Two-Errors`, 11 **axiom-free** Lean 4.36.0 theorems `[T1]`) proves exact uniqueness and max–min interval decoding under $e \le 2$ arbitrary corruptions (`deletion_iff_unique`, `four_iff_two`, `decode_exact_of_fits`), implemented as explicit 2-stage ReLU error-correcting circuits (`Gnomon-iWSP.md`) and 30/33/36-row odd-multiplier SiLU banks (`127,230` 4-deletions verified mod two primes `[T4]`).
  2. **Closed-Form Ternary Minimax Optimum (`SIGNAL_THEORY_DATA_MODELING.md` Thm 17 `[T2]`):** For $A = \mathbf{1}_5$, $e = 1$ ($s = 2$), $Z_i \sim \mathrm{Unif}\{-1, 0, 1\}$, exact variational conflict-cover minimax risk is **$R_* = 172/243 \approx 0.707819$**, beating the sample median ($212/243 \approx 0.872428$) by **18.87%** (`err = 0.0` in `SCHEMA-CYCLE-01`).

---

## BOOK III — Observation Budgets, Legal Multipliers & Stable Dilworth Conditioning

Book III is the quantitative heart of Gnomon: **how many measurements do you need, from which legal families, to survive $e$ corruptions, $a$ erasures, and stochastic noise without blowing up variance?**

### 1. Unrestricted Masks vs. Legal Families & Fractional Gaps
- **Prop. III.1 (Unrestricted Matroid-Union Budget Theorem) `[T1: LEAN]`:** For $L \subseteq K^X$ and observation banks $A_j$ ($j \in J$) with $\ell(S) = \dim(L \cap K^S)$ and $r_j(S) = \dim A_j(K^S)$,
  $$\min_{g \in (K^X)^J} \dim L(g) = \max_{S \subseteq X}\Bigl(\ell(S) - \sum_{j \in J} r_j(S)\Bigr),$$
  attained by disjoint binary masks $g_j = \mathbf{1}_{P_j}$ (`Budget.lean:minimax`, `partition`, `budget_iff`, `perturb`; `preprints/nonlinear-kernels`).
  - *Six-Sign Separation:* $q_{\mathrm{even}} = \lceil 2^{d-1}/d \rceil - 1 = 5$ even families suffice on $\{\pm 1\}^6$, whereas **5 pure even Walsh products cap at 30/32 odd modes** (exact exhaustion over $\binom{31}{5} = 169{,}911$ choices `[T4]`), proving that even a mild legality restriction strictly raises cost unless 2-term sums like $\chi_{13} + t\chi_{3456}$ are permitted.
- **Prop. III.2 (Legal-Multiplier Cut Criterion & Essential Dilworth Price) `[T1: LEAN]`:** For unresolved space $V$ ($\dim V = m$), legal families $W_j \subseteq V^*$, private dimension $c(T) = \dim \bigcap_{j \notin T} W_j^\perp$, allocations $n(T) = \sum_{j \in T} n_j$, and fault budget $s = 2e + a$:
  1. Uniform $s$-erasure / $e$-error correction holds iff $\forall T,\ c(T) > 0 \Rightarrow n(T) \ge c(T) + s$ (`Price.lean:deletion_cut`, `Superposition.lean:polymatroid_erasure_necessity`; Rado transversal sufficiency on paper `Revised.md` §1).
  2. When the catalog is **essential** ($c(\{j\}) > 0\ \forall j$), supermodularity of $c(T)$ yields exact Dilworth-truncation minimum budget:
     $$N_s = \max_{\pi \text{ partition of } J}\Bigl(\sum_{T \in \pi} c(T) + s|\pi|\Bigr)$$
     (`Price.lean:capacity_super`, `partition_price`, `kernel_price`; `preprints/legal-probes`).
  3. **Non-Uncrossing Fractional Gap (`Superposition.lean` `[T1]`):** Without essentiality, integral partitions are NOT tight: for 3 coordinate hyperplanes in $K^3$ at $s = 4$, fractional packing yields $15/2 \le \sum r_j \Rightarrow 8$ (`non_uncrossing_fractional_gap_8`), whereas every integral partition caps at $7$ (`non_uncrossing_integral_packing_le_7`).
  4. **Six-Sign Protected Bank (`even30.json` `[T2/T4]`):** Rebalancing the 5 even families from private dims $(4,4,4,6,6)$ (budgets `26/34/44`, Lean-certified in `Superposition.lean:bank_erasure_cert_{30,34,44}`) to $(2,2,2,2,2)$ drops the 2-error budget from **44 to 30 readings** (MDS distance 5; all $27{,}405$ 4-deletions verified nonzero over $\mathbb{Z}$), attaining the proved **9-Walsh-term minimum** (`Revised.md` §2).
- **Prop. III.3 (Gale–CS Conditioning Duality & Boolean Uncertainty) `[T1: LEAN]`:** For complementary orthonormal frames $Q^\top Q = I_k$, $P P^\top = I_d$, $PQ = 0$ ($k + d = m$), every erasure set $T$ satisfies $\|Q_{T^c} x\|^2 = \|x\|^2 - \|Q_T x\|^2$ and **$\sigma_{\min}(Q_{T^c}) = \sigma_{\min}(P_T)$** (`Superposition.lean:gale_sigma_min_eq`). Also verified in `Superposition.lean`: Walsh ball-sparsity $|\mathcal{S}| \ge 2^{d+1}$, Hankel $\det H = 4c_1 c_2$, and additive coherence uncertainty.

### 2. The Conditioning Phase Transition (`30 → 35 → 40`), Saturated-Core `q_*`, and Target Erasure Distance
Operating at the algebraic Dilworth floor `30` produced a startling empirical discovery (`2026-12-17_gnomon-guide-check`): `even30.json` suffers an $m_{123}$ noise multiplier of **`15,930`** (worst coordinate **`20,855`**, $\sigma_{\min} \approx 1.03\times 10^{-4}$), whereas 40 random readings in the exact same 5 families dropped the multiplier to **`91–172`**. Book III's Dec 17 theorems solved this phase transition completely:

- **Prop. III.4 (Deterministic Exact-Floor Obstruction & Isotropic Surplus Law) `[T2]`:** Even engineered full-spark frames at $n = m + s$ ($s \ge 2$) satisfy $\sigma_{\min}(A_{-D}) = O(n^{-3/2})$ for some $s$-deletion (`SIGNAL_THEORY_DATA_MODELING.md` Thm 3.9). For isotropic Gaussian banks with surplus $r = n - s - m$, $\kappa_D^2 \overset{d}{=} m / \chi^2_{r+1}$ (Thm 3.6).
- **Prop. III.5 (Local Private-Cut Schur Bound & Stable Dilworth Truncation) `[T2]`:**
  1. For any covariance $\Sigma$, $\kappa_2(A, \ell, s; \Sigma) \ge \max_{T: c(T)>0,\, \ell_T \ne 0} \kappa_2(A_{I_T} Q_T, \ell_T, s; \Sigma_{T|T^c})$ (requiring the conditional Schur complement, not marginal $\Sigma_{TT}$; Thms 12–13).
  2. For structured Gaussian family banks with minimum local surplus $r_{\min} = \min_{c(T)>0}(n(T) - s - c(T))$, $\mathbb{E}[K_s(A)^p] < \infty \iff p < r_{\min} + 1$, giving the **Stable Dilworth Budget** (Thms 14–16):
     $$N_s^{(p)} = \max_{\pi \text{ partition of } J} \sum_{T \in \pi}\bigl(c(T) + s + \lfloor p \rfloor\bigr).$$
     For the 5 even families ($m = 26, s = 4$): **`30` = identifiability** ($r_{\min}=0$, Cauchy $\mathbb{E}[K_s] = \infty$) $\to$ **`35` = finite mean** ($r_{\min}=1$, $\mathbb{E}[K_s^2] = \infty$) $\to$ **`40` = finite mean-square** ($r_{\min}=2$, `5/5` seeds win on all targets!).
  3. Thin-QR nullspace update computes $\kappa_D^2 = \|u_0\|_2^2 + \|R_D^{-\top} u_{0,D}\|_2^2$ in $O(s^2(n - m))$ (verified to $\le 3.16\times 10^{-10}$ across `1,493,940` 4-deletions in `7.5 s`, Thm 20).
- **Prop. III.6 (Obstruction A.1 & Saturated-Core Target-Specific Stable Dilworth Theorem) `[T2]`:**
  1. *Obstruction A.1:* Subsystem max-min $q_{\mathrm{sub}}(b; \ell)$ is **strictly non-tight** ($W_1 = \mathbb{R}^2, b_1 = 2; W_2 = \mathrm{span}(e_1), b_2 = 2; \ell = e_1$ has $q_{\mathrm{sub}} = 2$ but exact $\kappa^{-2} \sim \chi^2_3 \Rightarrow q_* = 3$).
  2. *Saturated-Core Reduction (`NEURAL_SIGNAL_DISCOVERY_THEORY.md` Thms A.2–A.4):* The supermodular potential $F_b(S) = b(S) - \dim W(S)$ has a unique inclusion-maximal maximizer $S_*$ (the **Saturated Core**, $H_* = W(S_*)$). Target $\ell$ is generically recoverable iff $\ell \in H_*$, minimum-norm decoders put $u_j \equiv 0$ outside $S_*$, and the **exact critical tail exponent** is
     $$q_*(b; \ell) = 1 + F_b(S_*) - \max_{R \subseteq S_*:\, \ell \notin W(R)} F_b(R),$$
     with $\mathbb{E}[\kappa^p] < \infty \iff p < q_*(b; \ell)$ (including a genuine $t^{-2}\log t$ orthogonal-helper log factor at $h = 1$, confirmed empirically at slope `1.6062`).
- **Prop. III.7 (Target Erasure Distance & Graph-Connectivity Synthesis) `[T2]`:**
  1. `THEOREM_MMA_AND_TARGET_DISTANCE.md` (`P.1–P.2`): Target erasure distance $d_\ell(A_b) := \min_{\ell^\top v \ne 0} |\mathop{\mathrm{supp}}\nolimits(A_b v)| = q_*(b; \ell)$ almost surely, collapsing adversarial row-erasure pricing to **$q_{*,s}(b; \ell) = \max\{q_*(b; \ell) - s, 0\}$**.
  2. `P.3–P.4`, `EEG.1`: For graph-edge observations $y_e = g_e(x_i - x_j) + \xi_e$, **$q_*(b; e_a - e_b) = \lambda_G(a, b)$** (exact edge connectivity between $a$ and $b$!), and a zero-sum contrast $\ell^\top x$ survives graph $G$ iff $\sum_{i \in C} \ell_i = 0$ on every connected component $C$ of $G$.
- **Prop. III.8 (Information-Theoretic & Query-Complexity Cousins) `[T2/T3]`:**
  - *Shannon vs. Hartley (`SIGNAL_THEORY_DATA_MODELING.md` R2 Thms 1–3 `[T2]`):* Worst-case Hartley max-fiber price $c_{\mathrm{disc}}(T) = \log_2 \max_y |F_{y, -T}|$ is **NOT supermodular** (counterexample $\{00, 01, 10\}$, slack $-0.4150$). Shannon private bits $c_H(T) = H(X \mid B, M_{-T})$ **IS universally supermodular** via strong subadditivity (matching Slepian–Wolf), though $\lceil c_H(T) \rceil$ and $H(T_0 \mid M_{-T})$ lose supermodularity.
  - *Adaptive Substitution/Erasure Query Bound (`gnomon-query-lane` `[T3]`):* $D_{e,r} \ge e + r + \max_{x, |E| \le r} \tau_{e+1}(\mathcal{D}_x; E)$, tight on bundle stars ($d(e+1)+e+r$ adaptive vs $d(2e+r+1)$ fixed).

---

## BOOK IV — Relational Data Modeling, Nuisance Geometry & Useful Analytics

Book IV translates Books I–III into concrete, battle-tested methodology for **real-world data modeling, feature stores, clinical/relational schemas, biosignals, and shift-robust discovery**.

### 1. Relational & ETL Fiber Calculus
- **Prop. IV.1 (Relational Attribution, Multi-Hop Fanout & Order Binding) `[T2]`:**
  1. *Transportation-Cycle Attribution (`SIGNAL_THEORY_DATA_MODELING.md` R1 Thms 1A–1B):* From row/column rollups $(X\mathbf{1}, X^\top\mathbf{1})$ of a nonnegative association table $X$, $T_C(X) = \langle C, X \rangle$ is recoverable iff $C$ annihilates all feasible alternating cycles — purely additive $C_{ij} = a_i + b_j$ when all $2 \times 2$ switches are legal.
  2. *Multi-Hop Join Fanout (R2 Thm 4):* In $A \bowtie B \bowtie C$ with bridge $X$, marginal rollup loses $T = a^\top X b$ whenever both $a$ and $b$ are nonconstant. Bilinear pre-pooling probes require rank $\mathop{\mathrm{rank}}\nolimits(P_I C P_J)$ continuously (though integer radix beats linear rank at dynamic-range cost).
  3. *Antisymmetric Temporal Binding (R1 §1.5):* For timestamped events $(a_i, b_i)$, $R_{\mathrm{ord}} = \sum_{i < j}(a_i b_j - b_i a_j)$ computes in $O(n\log n)$ via prefix sums, is row-order invariant, and flips sign under true temporal reversal.
  4. *Schema Repairs (`R2 Thms 5–6`):* Functional dependencies $X \to Y$ collapse group fibers; `COALESCE(x, 0)` merges $\{0, \bot\}$ (fixed by indicator $\mathbf{1}\{x = \bot\}$); `LEFT JOIN` requires **2 bits** $(b_{\mathrm{match}}, b_{\mathrm{null}})$ to separate `{absent, present_null, present_zero}`; fault-tolerant discrete schema repair is an exact Set Multicover IP $Hz \ge (2e + a + 1)\mathbf{1}$.
  5. *Whole-Feed Source-Block Cuts (R1 §1.6):* Surviving $s$ full-feed outages requires $n(T) - \mathop{\mathrm{TopSum}}\nolimits_s(n_j : j \in T) \ge c(T)$; duplicating columns derived from one indispensable feed ($c(\{j\}) > 0$) never buys feed-outage survival.

### 2. Nuisance Geometry & Regime-2 Cancellation
- **Prop. IV.2 (Semigroup Tolerance, Nuisance-Quotient Cuts & Regime-2 NP-Hardness) `[T2]`:**
  1. *Non-invertible Nuisance Semigroups (R1 §2.3):* A $\gamma$-Lipschitz decoder achieves uniform error $\le \varepsilon$ iff $\varepsilon \ge \frac{1}{2}\sup_{x,x'}[|T(x)-T(x')| - d_G(M(x), M(x'))]_+$.
  2. *Regime-1 Invariant Cuts (R1 §2.4):* Restricting probes to individually invariant subspaces $W_j^N = W_j \cap L^\perp$ preserves exact supermodular Dilworth pricing $N_s^N$.
  3. *Regime-2 Cross-Channel Cancellation (R2 Thms 7–10):* $\dim(W(S) \cap H)$ is **non-submodular**. For **generic** rows, spanning $H$ is still testable in polynomial time via $R_H(b) = R(b)$ (two ordinary submodular rank systems, Thm 7). For **engineered** minimum cross-family alignment $\min \sum_j \mathop{\mathrm{rank}}\nolimits(Z_j)$, the problem is **NP-hard** (Set Cover reduction even at $s = 0$, Thms 8–9). Separate matched-sign channels $(D+C, D-C)$ cost exactly $2(2e+a+1)$ vs $2e+a+1$ if canceled pre-fault (Thm 10).
- **Prop. IV.3 (The Four-Certificate Discovery Engine) `[T2 + T5]`:** Any candidate feature or pattern $\phi$ earns deployment only by passing four ordered gates:
  - **Certificate I (Admissible Novelty):** $\phi$ resolves a real collision fiber of $M_0$ on $\mathcal{A}$ (not already decoder-accessible from retained features — checked *before* adding columns!).
  - **Certificate II (Nuisance Legitimacy):** Simultaneous $(1 - \alpha)$ multi-environment residual CIs $I_e = [L_e, U_e]$ pass `STABLE POSITIVE` ($\min L_e > \theta_{\min}$ and $\max U_e - \min L_e \le \delta_{\mathrm{env}}$, R2 Thm 11; explicit **Observational Causality Obstruction**: cannot distinguish causal invariants from shortcuts whose confounding is constant across all training environments).
  - **Certificate III (Fault-Tolerant Statistical Accessibility):** Local private-cut conditioning $q_{*,s}(b; \ell) > 2$ (finite post-erasure variance) and cross-fitted orthogonal product bias $\|F - f_0\|_2 \|H - h_0\|_2$ controlled (Thms 4.2, 18).
  - **Certificate IV (Independent Confirmation):** Zero post-selection penalty on an untouched deployment-unit split (parents/patients/documents/volunteers — NEVER row-split, which created a **`40.6×` leakage illusion** `0.0246` vs `1.0` in `REL-PARENT-06`!), with Clopper–Pearson FWER bounds for unsupervised near-constraints (`Thm 19`).

### 3. Concrete Useful-Analytics Playbook — Where Gnomon Wins vs. Where Baselines Tie or Beat It

| Domain | Verified Operational Advantage of Gnomon (`[T2/T5]`) | Where Standard Baselines Tie or Beat Gnomon (`[T0/T5]`) |
|---|---|---|
| **1. Tabular, Relational & Clinical ETL** | • **Pre-training Fiber Audits:** Catches exact structural information loss *before* model training — FHIR `Claim.item.diagnosisSequence` (`7/10` ceiling vs `10/10` with links), SNOMED role-group Cartesian conflation, LOINC mass/molar conflation, `COALESCE`/`LEFT JOIN` NULL fibers, Simpson reversals, and `40.6×` row-split parent-leakage illusions (`REL-PARENT-06`).<br>• **Hybrid Extrapolation (`trained level + authored response`):** Attaching domain-authored age-response circuits to a trained `ExtraTrees` day-28 level improved late concrete MAE for **`24/24` authored circuits** (`TREES + Cown` = **`4.37`** on untouched `E20` vs `5.58 M1` and `6.25 EC2`).<br>• **Cross-Fitted / Heavy-Tail Invariant Discovery:** Certifies invisible higher-order interactions (`INV-MIXTURE-02`: shifted MSE `0.970` vs `2.236` baseline / `6.005` shortcut; `CORR-ENV-05`: `0.0625` vs `1.060` baseline / `2.969` pooled). | • **Standalone Authored Circuits (No Fitted Level):** Collapsed on untouched concrete `E20` (`7.40` vs `5.58 M1` — `H3` withdrawn!).<br>• **Clean Gaussian Linear Estimation:** Provably impossible to beat BLUE (`N.5`: `SAFE/BLUE = 1.0067` on Gaussian noise).<br>• **Constant-Confounding Observational Data:** Multi-env stability cannot separate causal features from unshifted shortcuts.<br>• **Clinical ML Note:** Current FHIR/SNOMED/LOINC workshops are synthetic/counted audits — **zero** measured clinical deployment gain yet. |
| **2. Biosignals & Physical Sensor Montages (EEG)** | • **Target-Priced Bipolar Montage Design (`EEG.1`, `P.3`):** On **real PhysioNet `EEGMMIDB` (10 volunteers `S001–S010`, 16-edge budget)**, target-priced `target_priced_k5m2` survived **`16/16` (100%)** 1-deletions and **`120/120` (100%)** 2-deletions (`mean rel_mse = 0.0148`, worst `0.0231`), while all three standard baselines (`star_plus_flanks`, `longitudinal_chain`, `uniform_global_16`) survived only **`8/16` (50%)** 1-deletions and **`28/120` (23.3%)** 2-deletions (worst `0.2169–0.5454`). | • **Full Electrode-Vertex Dropout:** All 4 montages got **`0/10`** exact survival under full physical vertex failure (vertex loss breaks edge-independence).<br>• **Raw Classification Ceiling on 2 Laplacians:** Motor-imagery LORO balanced accuracy averaged `64.9%` (`48.9%–100%`, classic ~30–40% BCI illiteracy), needing multi-target CSP/filter-bank expansion. |
| **3. NLP & Text Classification** | • **Exact Same-Multiset / Order-Sensitive Pairs:** Authored attention/WSP circuits crush bag-of-words on clean order-swap pairs (`30/30` vs `0/30` zero-attn / `11/30` SVM on TREC; `30/48` vs `8/48` in WPT-1).<br>• **Admissible-Input Recovery Check (Design Rule):** Saved wasted feature engineering on TREC by discovering all 500 clean profiles were already decoder-accessible from 2 retained moments. | • **High-Class Lexical Benchmarks (BANKING77, 77 classes):** WSP/WPT lost decisively to SVM (`59.55%` / `72.2%` vs `91.27%–91.4%` All-Train SVM; `4/48` hidden pairs in WPT-1); full positional recovery **hurt** `-4.74 pp` vs bag (`p = 1.85e-14`).<br>• **Prefix / Distractor Shifts:** `"please"` prefix crashed TREC full positional recovery **`84.8% → 44.4%`** (bag stayed `83.8%`); distractor frames dropped realistic language pairs `26/40 → 0/40`.<br>• **PubMedQA PQA-L:** WPT-2 (`61.4%`, F1 `41.95`) trailed BioBERT (`68.08%`, F1 `52.72`), and iterative refinement killed `"maybe"` recall (`10/55 → 0/55`). |
| **4. Vision & Sequential Representation** | • **Structured Non-Sequential Pixel Tools:** Hand-programmed iWSP reduction in Pixel Loom preserved `98.3%` of small details vs `75.2%` baseline (though new motion curves crossed their falsification line and were properly stopped).<br>• **Sequential Continual-Learning Discipline:** Gnomon sequential CIFAR-100 (`23.6%`) beat matched sequential Luna (`12.3%`, catastrophic forgetting) on `9/9` stages. | • **Shift-Sensitive Positional Probes on MNIST:** Clean `+0.64 pp` gain (`93.51% → 94.15%`) was **completely erased** by a 1-pixel right shift (`926` base vs `925` full of `1,000`), and incomplete 5-product probes tied full rank (`94.16%`).<br>• **Joint Trained Vision & Calibration:** Joint Gnomon (`34.1%`) beat sequential Gnomon (`23.6%`), and sequential WSP suffered logit deflation/explosion (`0%` recall on high-AUROC classes). |
| **5. Neural Interpretability & Circuit Engineering** | • **Exact Architectural Diagnostics:** Explains *why* unbiased ReLU/SiLU fails on odd interactions (Book II/V), *why* isotropic init starves weak modes (Riccati ODE), *why* weight decay kills weak features while coverage regularization saves them, and *why* post-pooling relational MLPs hit an absolute `2.01` MSE wall.<br>• **Shortcut Rescue (`SHORTCUT-CAP-03B`):** Unit-normalized env-gradient agreement broke same-sign shortcut capture (`+0.995/+0.85`), dropping shift MSE **`28,498×`** (`3.7704 → 0.000132`, `0` backtracks).<br>• **Equivariant Heavy-Tail Heads (`N.4–N.5`):** `SAFE` cut outlier MSE by **`-72.1%`** vs BLUE while remaining shift-equivariant to $\|a\| = 10^4$ (unconstrained MLP exploded to `1567.4`). | • **Dense High-Rank Signals (`Thm 4.3`):** Low-rank symbolic distillation loses $\ge 1 - r/d$ variance (`R^2 = 0.048` vs `0.997` full neural head) — undistilled neural candidates must stay eligible.<br>• **Unstructured High-Order Parities:** Still obey the exact CSQ barrier $(M-1)\tau^2$; no free lunch without partial parents (`Binding Fidelity Debt` $\prod \alpha_j^{-2}$). |
| **6. Transformer KV-Cache Compaction (`MMA`)** | • **Local Zero-Parameter Moment Matching (`MMA.2`, `MMA.5`, `MMA.7`):** Exact $b_{\min} = 1 + \mathop{\mathrm{rank}}\nolimits(C_{vk})$ virtual-slot simplex SVD achieves `O(||δ||^2)` local error (`1e-16` at anchor, `7.86×` lower multi-block error than uniform). On real GPT-2 Layer 1, `mma_uniform` improved `LogZ` (`0.1267` vs `0.1494`) and nearly tied `centroid_mass` (`0.0253` vs `0.0242`). | • **Real Pretrained Deep Layers (`GPT-2` Layers 5 & 10 — LIVE KILL-GATE FAILURE):** Single-anchor `mma_uniform` (`-105.1%` L5, `-469.6%` L10), `mma_adaptive` (`-302.9%`, `-1364.0%`), and `mma_keyed_am` (`-3934.9%`, `-2899.0%`) **lost catastrophically** to `attn_topk` and `attn_match_2026`! **Direct empirical confirmation of Theorem `MMA.6`:** single-anchor Taylor expansion diverges once real later queries leave the local anchor ball. |

---

## BOOK V — Neural Signal Discovery & Circuit Construction

Book V reframes deep learning through Gnomon's lens: **a neural network is an adaptive measurement constructor operating across Six Coupled Geometries** — (1) Fiber, (2) Interaction, (3) Cut, (4) Nuisance, (5) Dynamics, and (6) Confirmation — unified in the **NSDA** framework (`2026-12-17_neural-signal-discovery-theory`, `51/51` exact assertions, `46/46` empirical predictions, `0/18` null false confirmations across `666` endpoints) and **Sprint 1 Circuit Construction** (`2026-12-17_gnomon-circuit-construction-sprint1`).

### 1. Cut Dynamics, Double Descent & Mode Starvation
- **Prop. V.1 (Multi-Cut Double Descent) `[T2 + T5]`:** Measurement-space cuts (Geometry A: finite design-variance requires local surplus $r_j \ge 4$) and sample-space cuts (Geometry B: ridgeless variance decomposes additively across orthogonal blocks, $\mathbb{E}[\mathcal{V}] = \sum_j \mathbb{E}[\mathcal{V}_{N_j, p_j}]$) produce **localized** variance explosions invisible to global $p/N$ ratios: even at $p = 100{,}004, N = 104$, a single local $(4, 4)$ block forces infinite expected variance (`Thms 1.1–1.5`).
- **Prop. V.2 (Learned-Cut Riccati ODE, Mode Starvation & Coverage vs. Weight Decay) `[T2]`:** Under quadratic student Gram dynamics with coverage penalty $\frac{\gamma}{4}\|C - \tau I\|_F^2$, $C(t) = W^\top W$ obeys the exact matrix Riccati ODE
  $$\dot{C} = AC + CA - 2\beta C^2 \qquad (A = D + \gamma\tau I,\ \beta = 1 + \gamma),$$
  closed-form via $P = C^{-1}$. From isotropic initialization $C(0) = c_0 I$ ($\gamma = 0$), when the dominant mode $\alpha_1$ reaches half-saturation at $T_1$, every weaker mode $\alpha_2 < \alpha_1$ is polynomially starved: $c_2(T_1) = \Theta(c_0^{1 - \alpha_2/\alpha_1}) \to 0$ (`Obstruction B.1`). **Weight decay** $\frac{\lambda}{2}\|W\|_F^2$ permanently kills every weak mode with $\alpha_j \le \lambda$, whereas **coverage regularization** guarantees $\lambda_{\min}(C_\infty) \ge \gamma\tau/(1 + \gamma) > 0$ (`Thms B.1–B.3`).

### 2. Escaping Parity Blindness & Shortcut Starvation
- **Prop. V.3 (Partial-Parent SwiGLU Binding Leap & Binding Fidelity Debt) `[T2 + T5]`:**
  1. Unbiased ReLU/SiLU suffer global gradient zero (`Thm 2.1`, verified `1.15e-16` and `R^2 = 0.0`). Shifted hinges ($\mathbb{E}[H_3(Z)(Z-\tau)_+] = \tau\varphi(\tau)$) and **SwiGLU** ($B_{u,v} = (u^\top X)\sigma(v^\top X)$) break blindness.
  2. With partial parent alignment $\alpha = u^\top w_*$, SwiGLU correlation expands as $\mathcal{C} = 3c_2\alpha z^2 + D_\sigma h z^3$ with exact geodesic escape curvature **$\mathcal{J}''(0) = -6c_2\alpha$** (lowering information exponent $3 \to 2$; `128/128` escapes in median time `3.16` vs theory `3.125`, against `0/128` unanchored).
  3. *Finite-sample & $k$-way Debt (`Thms C.3–C.4`, `Obstruction C.1`):* Escape requires $\alpha > (\eta_{\mathrm{nuis}} + \eta_{\mathrm{samp}})/(6c_2)$, and chaining $k - 1$ imperfect parents attenuates effective signal by $\alpha_{\mathrm{eff}} = \prod_{j=1}^{k-1} \alpha_j$, keeping sample complexity $\prod \alpha_j^{-2}$ (exponential if $\alpha_j < 1$).
- **Prop. V.4 (Shortcut Starvation & Unit-Normalized Environment-Gradient Agreement) `[T2 + T5]`:**
  1. Scalar shortcut starvation obeys $\log(u(t)/u(0)) = 2\epsilon[(1 - \rho^2)\int_0^t(1 - u)\,ds + \rho a(t)]$ (permanent capture at $|\rho| = 1$). Rebalancing environments fixes *opposite-sign* shortcuts (`3A`), but leaves *same-sign* shortcuts ($\rho = +0.995, +0.85$) bit-for-bit trapped (`shift_mse = 3.7704`).
  2. Adding the zero-Hessian linear-time environment-gradient agreement penalty $\frac{\lambda}{2}\mathop{\mathrm{Var}}\nolimits_\omega(g_e)$ with **unit-shortcut-derivative normalization** ($P_i = S_i / \widehat{\mathbb{E}}_{e(i)}[S^2] \implies \partial\delta_e/\partial a \equiv 0$) raises the effective rate to $C_{\mathrm{env}} = 1 - \bar{\rho}^2 + \lambda\mathop{\mathrm{Var}}\nolimits_\omega(\rho_e)$, stable up to the exact **Coupled-Hessian Ceiling** (`Thm S.1`) — dropping `SHORTCUT-CAP-03B` shift MSE **`28,498×`** (`3.7704 → 0.000132`, `0` backtracks)!
  3. *Breakdown Obstruction (`Obstruction S.1`):* As $\mathop{\mathrm{Var}}\nolimits(\rho_e) \to 0$, holding $c$ constant requires $\lambda \propto 1/\mathop{\mathrm{Var}}\nolimits(\rho_e)$, amplifying fourth-moment noise.
- **Prop. V.5 (Certified Empirical Whitening, Dense Distillation Floor & Post-Pooling Impossibility) `[T2 + T5]`:**
  1. Discovery-only empirical whitening $\widehat{W} = \widehat{\Sigma}^{-1/2}$ achieves condition-free orthogonal recovery (`Thms D.1–D.6`; random-init 40D reaches `R^2 = 0.99977`, passing 4/4 gates).
  2. *Dense-Signal Distillation Floor (`Thm 4.3`):* Any rank-$r$ approximation of an isotropic dense quadratic loses $\ge 1 - r/d$ variance (`rank 2` on `d = 40` caps at `R^2 = 0.0478` vs `0.9974` full neural head).
  3. *Relational Post-Pooling Impossibility (`Thm 5.2`):* For centered orthonormal relation operators $K_0 \dots K_3$, *every* post-pooling predictor obeys $\mathbb{E}[(Y - f(L, \bar{z}))^2] \ge 2.01$ (`2.0425` observed), whereas pre-pooling neural achieves `0.00019` across unseen sequence lengths.

### 3. Constructive Attention & Equivariant Circuits (Sprint 1)
- **Prop. V.6 (Attention Retrieval Crossover & Residual Fiber Preservation) `[T2]`:** Linear rank-$r$ memory loses $\ge 1 - r/L$ MSE (`T1.1`); softmax retrieval crosses $p_j = 1/2$ at $L = 1 + e^{\beta\Delta}$ with exact MSE $\frac{L}{L-1}(1 - p_j)^2$ (`T1.3`); softmax is exact Bayes posterior under Gaussian query noise (`T1.5`); residual connections preserve fiber separation $(1 - L_F)\|x - y\| \le \|M(x) - M(y)\| \le (1 + L_F)\|x - y\|$ and SwiGLU escape curvature (`T1.6`).
- **Prop. V.7 (Moment-Matched Attention Memory `MMA` & Global Impossibility) `[T2 + T5]`:**
  1. At anchor $q_0$, softmax attention has local moments $\nabla\log Z(q_0) = \bar{k}$, $F(q_0) = \bar{v}$, and Jacobian $J_F(q_0) = C_{vk} = \sum \pi_i (v_i - \bar{v})(k_i - \bar{k})^\top$ (`MMA.1`).
  2. Exact virtual-slot price is **$b_{\min} = 1 + \mathop{\mathrm{rank}}\nolimits(C_{vk})$** (or $1 + \mathop{\mathrm{rank}}\nolimits(P^\top C_{vk} U)$ target-restricted, `MMA.7`), achieved with **zero trainable parameters** via centered isotropic simplex SVD (`MMA.2`), strictly beating all key subsets (`MMA.3`) with $O(\|\delta\|^2)$ local error vs $O(\|\delta\|)$ for centroids (`MMA.4`), and greedy optimal multi-block allocation (`MMA.5`).
  3. **Global Impossibility (`MMA.6`, confirmed on real GPT-2 L5/L10):** Exact global matching of $Z(q)$ on any open set requires retaining every distinct key. Single-anchor MMA fails catastrophically once queries drift beyond the local ball (`rel_err = 1.0049` synthetic; `-105%` to `-470%` on GPT-2 L5/L10).
- **Prop. V.8 (Nuisance-Null Signed Attention & Neural Pitman Correctors `SAFE`) `[T2 + T5]`:**
  1. Positive softmax pooling cannot resist arbitrary additive offset $b$ (`N.1`); segmented signed attention recovers $x$ identically for all $b$ (`N.2`, err `5.68e-14`; cf. Differential Transformer, Ye et al. 2024).
  2. Importing the **classical Pitman / MRE linear-model characterization** (Pitman 1939; Girshick–Savage 1951; Lehmann–Casella 1998 Ch. 3; Tilov 2010) and **Kagan–Linnik–Rao (1965, 1973 Ch. 7)** Gaussian-optimality theorem (`N.3–N.5`: exact affine equivariance $f(y + Fa) = f(y) + c^\top a \iff f(y) = w_0^\top y + g(Ry)$, with optimal $g^*(R\epsilon) = -\mathbb{E}[w_0^\top \epsilon \mid R\epsilon] \equiv 0$ on Gaussian noise) into neural head design (`SAFE`: $f_\theta(y) = w_0^\top y + g_\theta(Ry)$) guarantees exact shift equivariance to $\|a\| = 10^4$ and cuts heavy-tail outlier MSE by **`-72.1%`** vs BLUE (`0.0342` vs `0.1228`, unconstrained MLP `1567.4`). *(Do NOT claim `N.3–N.5` mathematically as new — see `CLAIMABLE_NOVELTY_CHARTER.md` Landmine L2!)*

---

## BOOK VI — Graph Edge Reconstruction (ERC): Linear Decks, Single-Leaf & General Closure

Book VI applies Books I–III to Harary's Edge Reconstruction Conjecture (ERC): every finite simple graph $G$ with $m \ge 4$ edges is uniquely determined up to isomorphism by its unlabeled multiset of single-edge deletions (ordinary spanning edge deck).

### 1. Linear Decks, Nonlinear Card Lifts & Tree Reconstruction
- **Prop. VI.1 (Kelly Counting, Mixed-Moment Sharpness & Clique Deck-Degree Theorem) `[T2/T4]`:**
  1. *Mixed-Moment Theorem (`gnomon-moment-geometry`):* The pooled edge deck determines $\mathbb{E}_\nu[\prod_i X_{H_i}(G)]$ whenever $\sum |E(H_i)| < m$, sharp at $\sum = m$ via signed star+matching mixtures; at $n = 5$, $4 d(F) = d(K_{1,4}) + 2 d(P_5) + d(C_4 \sqcup K_1)$ breaks convex $\ell_1$ relaxation despite unique single-parent deck.
  2. *6-Edge Binary Gate (`Revised.md` §3):* Among 21 unlabeled 6v6e graphs, the linear card matrix has rank `15`; one binary tree-presence hinge lifts rank `15 → 21` (for signed mixtures; ordinary single-graph ERC remains distinct).
  3. **Clique Deck-Degree Theorem (`Revised.md` §4 `[T2]`):** For $k \ge 4, m = \binom{k}{2}, N = \binom{n}{2}$, the indicator of $K_k \sqcup \overline{K}_{n-k}$ has exact polynomial degree in card counts: **`0`** ($n = k$), **`1`** ($n > k, N < 2m$, via Johnson commutation $D_{m+1}U_m - U_{m-1}D_m = (N - 2m)I$), and **`2`** ($N \ge 2m$, via random switching cube in $\ker D_m$; attained by $(y-1)_+/(m-1)$).
- **Prop. VI.2 (Line-Degree Moment $T(X)$, Convex-Hull Separation & Three Vertex-Deletion Types) `[T1/T2/T4]`:**
  1. *Line-Degree Moment (`Conditional.lean` `[T1]`):* $T(X) = \sum_{e} \ell_e^2$ ($\deg \le 3$) is deck-recovered via $\sum_C T(C) = (m-3)T(X) + w(X)$ (`line_moment`, `line_recovery`), exposing every graph with $m \ge 7$ from the convex hull of equal-support decks; single-card contained-support succeeded on **`273,162 / 273,162` connected targets** across $n = 6..9$ (`gnomon-cheap-coordinates` `[T4]`).
  2. *Integer Labelling Convex-Hull Separation (`gnomon-tensor-gluing` `[T3]`):* Graphs with $k$ twin classes are separated from the convex hull of all $(n,m)$ competitors at order $T(k) = \binom{2k}{2} + (k(k-1)+2)\lfloor \log_2 k \rfloor + 1$ independent of $n$.
  3. *Three Vertex-Deletion Types for Trees (`preprints/three-vertex-types`, 11 Lean 4.33.0 modules `[T1]` + paper proof `[T3]`):* 3 unmarked vertex-deletion types determine every tree up to the unique 6-vertex double-star vs $(1,1,3)$-spider exception (`Six.classify_double_star`, `Ten.exact_three` proving 2 types fail at $n = 10$; census through $n = 20$, `1,346,022` trees; end-to-end `TreeTheorem` remains paper-proved).
  4. *Tricyclic ERC (`preprints/edge-reconstruction-rank-three`, `197` Lean 4.33.0 declarations `[T1]` partial + `966,960` finite reps `[T4]`):* Reduces connected rank-3 ERC to finite check (`RankThreeERC` prop itself remains outside Lean).
  5. *Falsified Linear Shortcuts (`gnomon-erc-review`, `gnomon-erc-selectors` `[T0]`):* Uniform Tutte rank (`ker(L) ∩ ker(M1) = 0`) is **FALSIFIED** infinitely often at $D = 3$ (`Rank.md`); selected+mixed card sufficiency is **FALSIFIED** by Petersen-chain tripods ($12 + 60t$ vertices, `Challenge.md`); free endpoint-pair gradients are obstructed on paths $P_n$ ($n \ge 8$, `Flows.md`) and connected hub-joins $I_t \vee (h P_{3j})$.

### 2. Single-Leaf ERC Series (Independent of `MINSTAR` / `H02`)
When $G = C + xv$ has a single leaf $x$ attached to core $C$ ($\delta(C) \ge 2$, $B = V_2(C)$, $H = C - B$), the unique isolate card recovers $C$ directly.
- **Prop. VI.3 (First Complete Graph-Level Lean 4 Proof in the Single-Leaf Series — `OrdinaryIsolatedMark.lean`) `[T1: LEAN]`:**
  - `erc-fable-assist/OrdinaryIsolatedMark.lean` (**3,381 lines**, pure Lean 4.36.0, **0 Mathlib**, **0 `sorry`**, **0 warnings**, `[propext, Classical.choice, Quot.sound]`) formalizes `Ordinary.md` Prop. 1 from scratch on `Fin n`: exact `Graph n`, `Iso`, exact spanning `EdgeDeckEq`, Kelly binomial-star degree-histogram recovery (`degCount_eq_of_edgeDeckEq`), isolate-card core recovery, squared-degree mark recovery, special-card counting, opposite repairs, alternating simple-path mark-transfer induction (proving $C$ is bipartite between $\{r, r+1\}$ and $\{2\}$ with **no independence of $B$ and no degree gap**), three forced exchanges at an unmarked degree-$r$ ordinary vertex (`r ≥ 4` and `r = 3`), and machine-checked non-vacuity witness `k23Leaf_edge_reconstructible` ($K_{2,3}$ + leaf).
- **Prop. VI.4 (Complete Single-Leaf Ladder & Consecutive-Strip Closure) `[T2/T3]`:**
  - *Bivalent-mark foundations (`2026-12-16_gnomon-lts-pendant`, `gnomon-erc-regular-review`, `gnomon-erc-fibres`):* `Shadow.md` (legal $(k-1)$-shadow $\ge 2^k$), `Mixed.md` (two-leaf linear map), `Bipartite.md` (counterexample to shadow+mixed alone at $N = 4n+13$), `Gap.md` ($B$ independent + no consecutive degrees in $H$), `Isolated.md` ($d_H(p) = 0$), `Arms.md` ($A \ge 2r+1, A-1 \ne Q$), `Paired.md` (combined endpoint score $\ge 1$), `Closure.md` (**$A \ge 5, Q \ne A-1, |N_C(p)\cap B| \ge 3$**, no independence, no gap).
  - *Consecutive Strip $Q = A - 1$ (`A ≥ 5, |N_C(p) ∩ B| ≥ 3`, 3 new Dec 17 theorems):*
    1. **`CONSECUTIVE_CLOSURE.md` `[T2]`** (Rev 2 patched after internal referee caught Rev 1 Case 4b $a = z$; externally ruled `SOUND` by External Referee B and `SOUND AFTER STATED FIXES` by External Referee A; arithmetic in `ConsecutiveClosureAudit.lean` `[T1]`): closes all $d_H(p) \notin \{d_H(q), d_H(q)+1\}$.
    2. **`TIGHT_DIAGONAL_CLOSURE.md` `[T2]`** (0 gaps internal + both external referees): closes $d_H(p) = d_H(q)$ whenever $t_H(p) \ne t_H(q)$ or $c_F(H, p) \ne c_F(H, q)$ for some finite simple rooted $F$ with $\delta(F) \ge 3$ (via Key Local Invariance Lemma across nonadjacent deg-2 mark removal).
    3. **`DIRECTED_ARM_CLOSURE.md` `[T2*]`** (internal referee `SOUND AFTER STATED FIXES` with all 3 proof fixes applied; awaiting external review): closes $A > Q \ge 4, d_H(p) \ne d_H(q)$ under ($\star$: $Q < A-1$ or $d_H(q) \ne d_H(p)+1$) via No-Self-Loop + Directed Deficit-Switch Lemma — closing **`(5, 4, 2, 1)`** and completing **100% of off-diagonal cases** in the consecutive strip!
  - *Honest Unpatched Scope Bug Caught by External Referees:* Both `CONSECUTIVE_CLOSURE.md` §1 line 20 and `TIGHT_DIAGONAL_CLOSURE.md` §1 line 19 (and `DIRECTED_ARM_CLOSURE.md` Corollary) overstate that `Gap.md` fails everywhere on the remaining strip; External Referee A built explicit 10- and 12-vertex counterexamples where `Gap.md` still settles graphs inside `(i)` when $B$ is independent and $H$ is regular/gapped.
  - *Remaining Open Single-Leaf Frontier:* Inside the strip (non-`Gap`): doubly-tied tight diagonal ($d_H(p) = d_H(q) = A - 3$, all $t_H$ and $\delta(F) \ge 3$ counts tied) and `(5, 4, 1, 1)`. Outside the strip: $|N_C(p) \cap B| \le 2$ and $A \le 4$.

### 3. General ERC Campaign (`2026-12-17_erc-projects45` — 25 Papers, 22 Refereed `SOUND`)
For a hypothetical isolate-free rival pair $(G, H)$ ($m \ge 4, d = \delta(G) \ge 1$), partition $V = M \sqcup L \sqcup Z$ ($V_d, V_{d+1}, V_{\ge d+2}$), core $C = G - M$, $q = |M|$, $r = \min_{h \in Z} d_C(h)$.

- **Prop. VI.5 (Universal General-ERC Base) `[T2]`:**
  1. `MINPATH_PARITY_ERC.md` (#4): Minimum $(d, d+1)$-bridge-path length $\rho(G) = \rho(H) \in \{3, 5, 7, \dots\} \cup \{\infty\}$ is **odd and fork-free** (closing all even $\rho$, forks, and $d = 1$ finite-$\rho$), with explicit unique rival $H \cong G_1(P)$.
  2. `STAR_FIBER_ERC.md` (#5): 6-line Boolean Hard Lefschetz proves Vertex Packing `(VP)` $\sum_i \max(0, 2a_i - b_i) \le t$, Equality Unmasking `(EU)`, Disjoint Rewiring `(DR)`, Residual Proximity Matching `(PM)` + $2^s$ cube, and low 2-cut `(L2)` (closing `152,276/261,080` $n = 9$ graphs alone).
- **Prop. VI.6 (Regime 1 — Alternative `Sym(V)`-Free Real-Kernel Proof of Connected $\{\delta, \delta+1\}$-Bidegreed ERC) `[T2]`:**
  - **Prior-Art Calibration (`KNOWN` Theorem Statement):** All bidegreed graphs — and indeed all graphs without three consecutive degrees ($m \ge 4$) — were already proved edge-reconstructible by **Myrvold, Ellingham, & Hoffman (1987, *JGT* 11:281–302)** (only *vertex* reconstruction of consecutive $\{d, d+1\}$-bidegreed graphs remains open).
  - **Our Contribution (The Real-Kernel Proof Engine Lifting to Box 1):** Our computer-free refereed `SOUND` chain (`#4 → #5 → #11` Girth $\ge \rho+2$ & `(RB)` $\to$ `#18` Global Contraction & Lemma B1 $\to$ `#19` **Short-Path Interior Surgery `(SPS)`** killing **ALL odd $\rho \ge 5$** over $\mathbb{R}$ without `Sym(V)` and forcing `(S4-ALT)` at $\rho = 3$ $\to$ `#22` Act I: $C_{\mathrm{dist}}(K_P) = \varnothing$, pairwise-disjoint 3-bridges, universal $R_y = \{t^*\}$, $\mathop{\mathrm{dist}}\nolimits_X(V(P), V(Q)) \ge D_* + 2$ $\to$ `#23` Acts II–III: arbitrary-$\mu_3$ $315$-dim `(MASTER)` $\to$ $BKG(7,3)$ mobility + Endpoint Balance + **Exchange-System Growth**) operates directly on real edge-deletion kernels and **lifts in Draft `#24` to Box 1 high cores whose ambient graphs $G$ DO contain $\ge 3$ consecutive degrees** (strictly outside MEH 1987!).
- **Prop. VI.7 (Box 1 — High-Minimum-Degree Cores $L = \varnothing \iff \delta(C) \ge d + 2$) `[T2 + T3]`:**
  - Exact equivalence $L = \varnothing \iff \delta(C) \ge d + 2$ (`#7` Cor. 1b `[T2]`). Refereed closures: all regular high cores, $R - e_0$, segregated/singleton-orbit bidegreed cores, Conditions 1–7 (`#3` `[T2]`), single-leaf $\delta(C) \ge 3$ (`#2` `[T2]`), all even $\rho(C)$ (`#4` `[T2]`), and **all odd $\rho(C) \ge 5$** (`#19` Thm 1.1 `[T2]`).
  - **Unrefereed Draft `#24` (`BOX1_SIGNED_CORES_AND_SUPPORT_IMPLICATIONS_ERC.md` `[T3]`):** Lifts `#22–#23` without `Sym(V)` or ternarity to `(SK3-CONST)`, proves `(SK3-SINGLE) => f == 0` closing **100% of connected $\{r, r+1\}$-bidegreed Box 1 high cores** + tight $q = \delta + 1$ signed cores, and classifies support-implication down-kernel modules $\mathcal{M}(k+t, k; \vec{E})$ (vanishing iff $|R(\vec{E})| \ge t - k + 1$).
- **Prop. VI.8 (Box 2A — Zero-Floor $E(M, L) = \varnothing$, Regimes 2 & 3) `[T2 + T3]`:**
  - Universal Zero-Floor Star Forest ($G[L]$ star forest, `#6` Thm 1), 100% No-Pure ($P = \varnothing$) closure (`#6` Thm 2), $\mathop{\mathrm{Aut}}\nolimits(C)$-orbit load contiguity (`#7` Thm 1), Frozen Partial-Pure ($r \ge d+3$, `#8` Thm A).
  - Global incidence system `(SYS)` $\implies$ `(MU)` + `(H2)` + **Overlapping-Face Annihilation `(OFA)`** ($q \ge r+1$ pure, `#9`) + `(TD)` + **Affine Translation-Slice / Polar-Tensor Bounds** (closing $N \le 2d$, $(1,3)$, hyperplane walls at $(1,4),(2,5)$, Bézout $q \ge 3r$ at $(1,5)$, and $N \le 2r+1$ at $d=1, q=r+1$, `#21`) + **Two-Orbit Core Rigidity** (closing all $d=1$ pure Box 2A with connected dominated $\{r,r+1\}$-bidegreed core, `#20`) + **Intrinsic Boundary $r = d+2$** 4-way classification & Enlarged-Row $(U,S,J)$ (`#10`).
  - **The Linear-vs-Two-Orbit Wall in Regime 2 (`#21` Thm 7 `[T2]`, Unrefereed Draft `#25` `[T3]`):** Linear `(SYS)` + $S_N$-invariance + **even common joint $(x, y)$-bidegree multisets** admit explicit large-$N$ falsifiers at every $r \ge 2$ (`N = 6,328` Mode A; repaired Gnomon `N = 17,204` at $r \ge 3$ Mode B, `#25` Thm 1), whereas **two-orbit / positive single-step-run FDS rigidity collapses all of them** (`#25` Thms 2–3).
- **Prop. VI.9 (Box 2B / Regime 4 & Named Pendant-Parity Spectral Repairs) `[T2/T3]`:**
  - Box 2B (safe edges + $L \ne \varnothing$, especially floor edges $E(M, L) \ne \varnothing$) remains the largest open slice of general ERC, constrained by `(VP)`/`(EU)`/`(L2)`, `MINPATH_PARITY`, `Coupling.md`, `Peeling.md`, `Promotion3.md`, and single-leaf criteria.
  - In the named pendant-parity branch ($r \ge 4$ independent marks of degree $a$, even lifts, no odd lift), spectral dimension progresses `25a/16` (`Four.md`) $\to$ `21a/13` (`Grid.md`) $\to$ **strictly `> 18a/11`** (`Eight.md` `[T3]`, killing equality via $b \equiv 2 \pmod 4$ divisibility).

---

## BOOK VII — Switching Reconstruction, Dual Point–Line Codes & Symmetric Varieties

Book VII shows the exact same deletion-kernel, Walsh-character, legal-mask, and orbit-rigidity machinery acting on three companion open problems.

### 1. Stanley's Switching Reconstruction Conjecture
- **Prop. VII.1 (Walsh Middle-Layer Obstruction & LTS Reduction `R3.H2.R1`) `[T1: LEAN]`:**
  1. `Deck.lean` (`gnomon-switch-walsh-lean`, 56 theorems, Lean 4.33.0 `[T1]`): On the switching hypercube $\mathbb{F}_2^n$, the switching operator $L$ has Walsh eigenvalue $n - 2|S|$. Equal unlabeled switching decks force $F_T$ onto the **pure middle layer $2|S| = n$**, proving **`4 ∣ n`** (`collision_four_dvd`), full reconstruction for **`4 ∤ n`** (`reconstruction`), support floor $|\mathop{\mathrm{supp}}\nolimits| \ge 2^{n/2}$, and `parents_in_class`.
  2. `opg-switching-reconstruction-conjecture.R3.H2.R1.lean` (Lean 4.33.0 & 4.33.1 + `lint.py` + `OMA guard: ok` `[T1]`): Reduces the open $4 \mid n$ core cleanly to **`H1`** (rule out minimal $2^k$ alternating support) and **`H2`** (above $2^k$, exhibit a nonzero off-middle Walsh moment).
- **Prop. VII.2 (Exact Masked-Deletion Algebra & Imprimitive Contiguity) `[T1: LEAN]`:**
  - `SwitchingMasks.lean` (`2026-12-16_neon-switching-imprimitive`, 28 Lean 4.33.0 theorems `[T1]`): Formalizes the graded hypercube commutator algebra ($[D, Z_i] = 2D_i$, $[U, D_i] = Z_i$, $(DU - UD)f(S) = (|\alpha| - 2|S|)f(S)$), **exact isotropic mask gain** ($\|D(gh)\|^2 = 2\|gh\|^2$, `odd_block_kills_mask_kernel`), middle-trade complementation & $2^r$ floor, and **zero-assumption imprimitive block-occupancy contiguity** (forcing strict balance for 2 even blocks).
- **Prop. VII.3 (Support Doubling, Binary Span, Group Closures & Imprimitive Wreaths) `[T3/T4]`:**
  - *Support & Span (`Switching-Bound.txt`, `lts-sw-next`, `lts-swsubmit/H1.md`, `lts-span-bound` `[T3]`):* Resolves `H1` on paper and pushes any switching collision ($n = 2k \ge 8, 4 \mid n$) to **$|U| \ge 2^{k+1}$** (component-wise under Hamming-distance-2 moves, strict if $|\mathop{\mathrm{Aut}}\nolimits(G)| \ne |\mathop{\mathrm{Aut}}\nolimits(H)|$), $\dim_{\mathbb{F}_2}\mathop{\mathrm{span}}\nolimits(U) \ge k + 3$ ($n \ge 12$) and $\ge k + \lceil(k-4)/5\rceil$, plus exhaustive verification of all **`12,346` graphs on $n = 8$** (`OrderEight.py` `[T4]`).
  - *Group & Wreath Closures (`Switching.md`, `Pairs.md`, `Blocks.md`, `Spectral.md`, `Proof.md`, `WREATH_ANALYSIS.md` `[T3]`):* Reconstructs primitive two-graph groups for **$n \ge 92$** (Maróti Thm 1.1), pair-primitive for **$n \ge 76$**, $\ge 4$ odd orbits, large block-primitive groups ($m \ge 92 + 6\log_2(t/2)$), and under 2 fixed vertices proves $r \ge 7$ odd, $4 \mid v$, **$v$ is not a power of 2**, eliminates doubly transitive largest orbits, eliminates double-non-Alt wreaths $P_b \wr G_q$ for **all $b \ge 95, q \ge 2$**, forces $(b+1) \mid q$ on full-base blocks, and eliminates all $a = 1$ linked twin-module chains.
  - *Deck-Recoverable ReLU Criterion (`Switching-Probes.md` §5 `[T3]`):* Reconstructs graphs with all degrees in $[n/2 - 3, n/2 + 2]$ and $< n/4$ vertices at $n/2 - 1, n/2$ via pre-averaging ReLU margin finite differences.

### 2. Adriaensen Cylinder Conjecture & Algebraic Satellites
- **Prop. VII.4 (Odd-Characteristic Plane Distance & Cylinder Conjecture for Dual Point–Line Codes) `[T1: LEAN + T2: REFEREED]`:**
  - *End-to-End Odd-Characteristic Plane Distance (`TwoSignsCore/Geometry/Syzygy/Distance.lean`, `6,675` lines, Lean 4.33.0 + Mathlib, `[propext, Classical.choice, Quot.sound]` `[T1: LEAN]`):* Machine-checks end-to-end the unconditional exact minimum weight $d(\mathcal{C}_1(2, q)^\perp) = 2q - (q - p)/(p - 1)$ for every odd prime power $q = p^e$ (`plane_dual_min_weight_lower_bound`, `plane_dual_min_weight_exact`, combining the gradient-syzygy/crossing-form lower bound with the classical Lavrauw–Storme–Van de Voorde $(x, x^p)$ graph upper bound `exists_dual_codeword_of_weight_d0`) and the two-symbol theorem at $q \ge p^2$ (`plane_dual_two_symbols`). Part B (§§4–5 collinearity for prime $e$ or $e = 4$) of `TwoSigns.md` and the all-dimensions point–$t$-flat distance $q^{n-t-1}(2q - h)$ in `AllFlats.md` are independently refereed written proofs (`[T2: REFEREED]`).
  - *Cylinder Conjecture Reduction & Lift (`arxiv-2601.12451.R2.lean` + `arxiv-2601.12451.R2.H1.lean`, Lean 4.33.0, `[T1: LEAN]`):* Reduces Adriaensen Conjecture 1.10 (`arXiv:2601.12451`) in all characteristics via translation periods & transvection shears to `H1` (**discharged completely in Lean 4.33.0** as `OMA.solution : H1`) + `H2` ($\ge q^{n-2}$ support-preserving translations, open).
- **Prop. VII.5 (Symmetric Varieties, OA Symmetry, Projective Stabilizers, GCT & Weak Strassen) `[T1/T2/T3]`:**
  - **$\neg(\text{L-gct-199})$ (`2026-11-23_gnomon-L-gct-199-obstruction` `[T1/T2]`):** Every doubly centered level space $L \le W_{4,5} \subset \mathbb{C}^{4 \times 5}$ ($M_2 = M_3 = M_4 = 0$) has **$\dim_{\mathbb{C}} L \le 4$** (sharp; $M_4$ essential to kill 5D $L_{\mathrm{QC}}$; algebraic certs in Lean 4.36.0 + `Lgct199_Branch1Core.lean` Lean 4.33.0).
  - **Weak Strassen Step `mo-444412.R1.H1` (`lts-frontier/proofs/mo-444412.R1.H1.lean` `[T1]`):** Lean 4.33.0 (`OMA guard: ok`) Nullstellensatz + Zariski specialization preserving exact ranks $(R(A), R(B), R(A \oplus B))$ — *priority explicitly credited to XIE JIN's external `MatrixLinked.lean`*.
  - **OA LP Symmetry (`gnomon-oa-symmetry` `[T3]`):** Full permutation group preserving uniform $t$-marginals on $\prod A_j$ classified completely with exact 3 exceptions.
  - **Projective Construction Stabilizers (`gnomon-projective-symmetry` `[T3]`):** $H \le S_n$ is the exact stabilizer of a rational $\mathrm{PGL}_r$-equivariant map $(\mathbf{P}^{r-1})^n \dashrightarrow \mathbf{P}^{r-1}$ iff $\gcd(r, |O_1|, \dots, |O_s|) = 1$ (built directly from Book I's rank-1 contrast!).
  - **Segre Ring Second-Excess Stabilization (`gnomon-second-excess` `[T3]`):** Exact generic singular-vector span $\min\{s, ld - \binom{l}{2}\} - g$ classifying all $k \ge 3$ formats stabilizing at $N+1$ (4 formats) and $N+2$ (6 formats).

---

## BOOK VIII — Coding Theory, Proximity Gaps & The KoalaBear / $\mathbb{F}_{97}$ Campaigns

Book VIII applies filtered projections, integer incidence, Hasse-derivative jet ranks, and higher-order lifting to Interleaved Reed–Solomon (IRS) proximity-gap soundness (`better.codes` Proximity Prize).

### 1. Generalized-Weight Projections & 32-Point $\mathbb{F}_{97}$ Cubics
- **Prop. VIII.1 (Projection Profile & Coset Polynomial) `[T2/T4]`:** Excess hits obey $kt - n \le E \le F_C(k, R) = \max \sum \binom{l_i+1}{2}(n - D_{r_i})$ (`gnomon-projection-profile` Thm 1). For shortened extended Hamming codes, exact radius-3 list sizes depend on rank plus **2 binary bits** (implemented as an exact ReLU circuit). Below minimum distance, $N_j(Q) = \sum_r c_{jr} \prod_{i=0}^{r-1}(Q - q^i)$ (Thm 5; on $\mathbb{F}_{97}$ cubics, $N_3(Q)$ has exact degrees $9, 6, 3$ at $t = 11, 12, 13$ with $M = 893{,}632$).
- **Prop. VIII.2 (Five Cubics One Centre & Single-Line Reduction) `[T1 + T4]`:**
  1. Over $H = \langle 28 \rangle \subset \mathbb{F}_{97}^*$ ($n = 32, d = 3, t = 12$), exact maximum list size is **5** at every interleaving depth (`Five.lean`, `Count.lean` Lean 4.36.0 `[T1]`; `Witness.checkFive` axiom-free). Translating $C - y$ preserves all tensor cut ranks while moving list size `1 → 5` (iWSP minimax error $\ge 2$; mirrored by the $\mathbb{F}_{19}$ degree-2 RS cut-rank counterexample `72` vs `0` size-3 cosets).
  2. At $t = 6$ agreements (`gnomon-puzzle-transfer/Scalar.md` `[T3/T4]`): any list of $L \ge 1{,}469$ vector cubics lies on **one scalar line**, reducing the global list cap $L \le 1{,}550$ without loss to bounding scalar 6-hit neighbors $N_f(R, a) \le 105$ across `14,448` dihedral orbits.
- **Prop. VIII.3 ($\mathbb{F}_{97}$ Edge-Marginal No-Go & Higher-Order Clique-Cover Breakthrough) `[T4]`:**
  - `2026-12-16_neon-f97-cubic-cycles` proved a sharp **no-go barrier for ALL edge-marginal / pair-cycle LPs**: the uniform mixture of 20 single-triple coboundaries obeys *every* cycle inequality (lengths $3..26$) while pinning every edge-marginal LP at **$\ge 126.53$** on `R_534` and `R_13334` (true mean `1.80`).
  - Lifting to exact branch-and-bound $K_5 + K_6 + K_7$ **capped clique coboundary covers** smashed the `126.53` barrier to **`121`** (`121.39` on `R_534`, `122.09` on `R_13334`, `115.66` on `R_4202`), against best raw-$\mathbb{F}_{97}[x]$-verified lower bound **`N_f = 54`** — scaling as $\Theta(1/k)$ and projected to cross `< 105` at $k = 9$.

### 2. KoalaBear IRS Soundness Campaign (`better.codes`, $p = 2^{31} - 2^{24} + 1$, $n = 2^{18}$, Rate $1/2$)
All Koala IDs (`6982`, `6987`, `6990`, `6993`, `6994`, `7000`, `7042`, `7043`, `7078`) target `ProximityPrize.Benchmark.ProtocolClaim B P Q` (centibits $B$) by partitioning pole overhead $1 \le h \le e \le H$ into `Low`, `Middle`, `Link`, and `Far` windows:

| Target (`B`) | $A$ (of $2^{18}$) | Exact Current Status | Decisive Technical Result & Remaining Wall |
|---|---:|---|---|
| **`69.93`** (`v31`) | `179,506` | **`[T1: LEAN]` LIVE ACCEPTED BASELINE** | 862 Lean files (`5.54 MiB`), `Low93 [1..2411]` + `Middle93 [2412..2669]` + `Link08 [2670..3062]` + `Far [3063..34203]`. |
| **`69.94`** | `179,497` | **`[T1]` CONDITIONAL; `[T4]` HARD `Box₄` WALL** | `Conditional6994.lean` (872 mods) leaves 24 poles `[2404..2427]`. Wave-8 exact-integer/LP audit proves **no parameter retune of `Low93`/`Middle93` closes it** (hybrid absolute limit leaves **15 poles `[2410..2424]`**, `20` cleanly `[2407..2426]`). Needs a **5-jet / wider low bank**! |
| **`70.00`** | `179,438` | **`[T4]` OPEN NARROW FRONTIER** | Gap cut 73% to **`277–283` poles `[2255..2531]`** (`Low` + `ThreeJets` to `2254`; `Middle93 + C18 + TwoPoleOrder1` from `2532`); Wave-8 rescued `Link08 [2801..3037]` from `-728T/-1096T` to **`+196.6T / +26.0T`** with zero new `BankOK` proofs. |
| **`70.42` / `70.43`** | `179,031` / `179,021` | **`[T1]` 7/7 LEAN 4.36.0 MODULES VERIFIED; SINGLE ATOMIC OBSTRUCTION** | `ContactCorankPPProbe.lean` + 6 modules (all `< 16 MiB`, zero `sorry`) reduce **100% of BOTH `70.42` & `70.43`** to **`OpenLemmaBPP`** on the low-$e$ strip (`33.8%` / `33.3%`). Wave-7 retired Fourfold-Contact `FD` (`[T0]`) and proved **`Theorem A1` ($3\deg X \le D\deg S$)** closing **100% of liftable 2D & non-integrable $\mathbb{P}^4_F$ surfaces** — isolating the sole surviving obstruction: **$2.73\times 10^{17}$ polynomials on an integrable non-liftable 2D surface (`K1`/`K2`)** (attackable via `Mark-Union Quotient Pinch` at $L = 6..9$ marks). |
| **`70.78`** | `178,682` | **`[T1]` STANDALONE PURE-`Init` LEAN CERTS; `6.06%` GAP** | Kernel-proved **Universal 2-Jet SOS Obstructions** (`sixPerNode` $\forall h \le 2824$; `Helper5` $\forall h \le 3496$), closed `[1..1876]` & `[4050..35851]`. **HUGE UNHARVESTED ASSET:** kernel-proved **`Box₅`** (`h \le 3052`) and exact-DP **`Box₆–Box₈`** (`h \le 4642`) — never yet ported down to `69.94` / `70.00`! |

*(Auxiliary Lean 4.36.0 KoalaBear modules also verified: `FilteredMinors.lean` proving $A = 179,610$ is the exact fixed-box floor; `FrobSupport/Target/Link/Dimension/Residue.lean` pushing conditional Frobenius height to `802`/`817`; `IntegerIncidence.lean` proving $(M-1)q \le ub < 2qb \Rightarrow M \le 2b$ and `+65.16%` surface degree allowance; `Twin.lean`, `SeedBank.lean`.)*

---

## BOOK IX — Arithmetic Dynamics, Puzzles & Decisive Negative Controls

Book IX records both the remarkable positive theorems in arithmetic dynamics and the **hard negative controls** that sharply bound where Gnomon's tensor/probe methods do *not* transfer.

### 1. Arithmetic Dynamics (Althöfer Prizes 0 & 3)
- **Prop. IX.1 (Althöfer Two-Player `3n ± 1` Game — 15/15 Pure-`Init` Lean 4.36.0 Modules) `[T1: LEAN]`:**
  - `2026-12-13_althofer-2p-3n1` (`194` `.lean` files, `27,858` disjoint certs, zero `sorry`/`native_decide`, standard axioms; `AlthoferTerras` uses only `[propext, Quot.sound]`):
    1. **Grand Trichotomy:** `3/8` Pillar-1 ($SG = GS$), `3/8` Pillar-2 ($S^2 = SG$), `2/8` High-$v_2$ Seam (`100%` 1-step Seam escape).
    2. **`60.6086%` (`89,371/147,456 > 3/5`)** universal $\min(D)$-exclusion (`AlthoferSixtyCover`, $n \ge 9\cdot 2^{17}$).
    3. **`29.8950%` (`2,449/8,192 > 2/7`)** unconditional multi-step forced descent (`AlthoferForcedDescentCover`, zero `< n_0` assumption).
    4. **Global Escalator Reduction (`pureDW_non_escalator_implies_no_draws`):** Reduces $D = \varnothing$ globally to Pure-DW on $y \not\equiv \pm 1 \pmod{64}$.
    5. **Pure-`Nat` Terras Exponential-Decay Theorem (`AlthoferTerras` `[T1]`):** Exact symbolic crossing pinned at **`M* = 24`** (`0.9909`), dropping to **`0.8246 ± 0.0782` at `M = 28`** (clearing `+0.05` Markov shift; `100/100` unbiased $10^{12}$ extinction at `d = 34–36`; CF cycle bound $\ell \ge 31{,}867$ above $10^9$).
  - *Core Gnomon Bridge:* Raw mod-$2^k$ features ($k = 2..11$) have minimax error `= 1.0`, whereas retaining the local confluence DAG + $v_2$-index yields the `60.6%` Lean cover and an exact bond-dimension-2 bit-train MPS on $1 \bmod 8$.
- **Prop. IX.2 (Stochastic Collatz & Tensor-Train Separation) `[T2 + T4]`:**
  - `2026-12-13_gnomon-collatz-12h`: Exact two-sided primal/dual integer DP pins maximum uniform depth `K* = 42, 46, 53, 71, 77, 82, 85, 91` across 8–24 bits (`763,363,328` cells replayed), proving hitting probability **$q(n) \ge 31.9354\%$ for all odd $n < 2^{64}$** (and separate fractional-power **`80.0709%`** for $n < 2^{32}$ in `gnomon-excursions`), while proving an exponential precision wall $\Omega(\sqrt{K} 2^{0.013205K})$ for uniform-depth additive certificates.
  - *Query-vs-Transition Rank Gap (`gnomon-moment-geometry` `[T2]`):* Interleaved LSB-first bit-train of $(3^s u + b) \bmod 2^r$ has exact TT-rank **$3^s$** (vs $2^r$ uncoupled), whereas asking only for **strict descent** $T^k(n) < n$ collapses to **2 states** (one borrow bit)!

### 2. LeftToSolve Platform & Compact Circuit Certificates
- **Prop. IX.3 (Compact Circuit Certificates `GCC` & LTS Archive) `[T1: LEAN]`:**
  - `2026-12-02_vor_gnomon-compact-certificates`: Slack-indexed live-wire kill rules (`live_unate`, `live_two_binate`, `live_clique`) compressed 13-gate Lean 4.36.0 proofs ~10× (`13,154 → 1,383` states; accepted PR #147343).
  - `2026-11-30_lefttosolve` + `2026-12-13_gnomon-reductions`: `2,753` sealed + `149` later Lean 4.33.1 proofs (`LEMMA_SHELF.md`, 11,267 lines), including McKay `mo-506044.R1.H2` (PR #286359) and archived finite check `mo-515645` ($n \le 52$, **superseded Dec 15, 2026** by Vamshi Jandhyala's all-$n$ Lean 4 proof `hexagon:2612.02557v1`). All 6 Dec 2 Erdős prize probes stopped without closure (Erdős 66 Route R-B remains open).

### 3. Puzzles & Decisive Cryptanalytic Negative Controls (`[T0]` Honesty Ledger)
- **Peter Todd Hash Bounties (`2026-12-13_iwsp-tensor-puzzles` `[T0/T4]`):** Full SHA-256, RIPEMD-160, HASH160, HASH256, and 220-round MiMCSponge remain **`INFEASIBLE-COMPUTE`**. Diagnostics succeeded structurally (carry-dropping minimax error $(w-1)/2 \to 0$; RIPEMD-160 wire-crossing & `Count.lean` $+138.6\%$ neutral-word separation; Poseidon `M_weak` vs Cauchy fibre separation), while quadratic quotient `SPEC E2` returned `0/64` on SHA-256/RIPEMD-160, binary `Count.lean` proved algebraically vacuous for $t \ge \frac{2}{3}n + \frac{3}{4}$, and GSMG.io returned `0/9` clean null.
- **ARX→SAT Cryptanalytic Kill-Switch (`2026-12-16_neon-iwsp-lean-arx` `[T0]`):** **HARD NULL (`0/3` gates).** Exact 64-pt FWHT beat optimized 2-sparse legal frame + OMP by **`13.7×–30.9×`** in `SNR/ms` on 2-round Speck32/64; on 30 locked 4-round Speck32/64 CDCL SAT instances (`Cadical195`), carry-hull biases attenuated (`median max|ε| = 0.2029`), yielding `-1.4%` conflicts / `-4.7%` time (95% CIs cross `1.0`). Permanently retires black-box local iWSP hints for ARX-CDCL.
- **GemFinder `9vw04` Four-Stage Arc (`[T0 + T2 + T4]`):**
  1. On-chain proof (`2021-01-05`) ruled out literal `9vw04` in WIF; `42M` BSGS + `40.8k` KDF + `49.5k` WIF windows returned 0 hits.
  2. Exact finite-fiber censuses (Model A: `39,312` layouts; Model B: `6,336`) **falsified every global anomaly** (lag-29 collapsed to `41.6%/65.3%`; sign-regime flip to `28.0%`).
  3. **Weighted Halfspace-Depth Overturn (`gnomon-next-directions/GemFinder.md` `[T2]`):** Proved that multiplicities `(40, 40, 20)` on `x - 2e_8, x, x + 2e_8` force EVERY linear score on the reference board to have tail $\ge 5/264 \approx 0.01894$ (`0.1527` given `score ≥ 137`), refuting Dec 15's claimed `< 0.001` "clean null". Standing verdict: ***"no validated excess; no validated clean null — parked pending maker evidence."***
  4. *Retained exact math (`Layouts.md`):* Complete marginal order drops `11/10 → 7/6` at `score == 137`; every terminal ambiguity must touch **score 132** and span $\ge 9$ scores; conditional query optima `12/15` clean and `25/31` 1-sub.

---

## BOOK X — The Grand Synthesis: Ten Missing Gaps, Unharvested Bridges & Obvious Extensions

Viewing all nine Books simultaneously reveals **ten high-leverage gaps and immediate cross-pollinations** that were invisible inside individual run silos:

### A. Unharvested Cross-Domain Transfers (Ready to Execute Immediately)

1. **UNHARVESTED TRANSFER #1 — Port `Koala 70.78`'s Kernel-Proved `Box₅`–`Box₈` Down to `69.94` & `70.00`:**
   - Wave-8 (`2026-12-17_neon-k7042-wave8`) just proved that `Row4Bank24000` (`Box₄`) hits an unbreakable 15–20 pole wall (`[2410..2424]`) at `69.94` and widens to a 277-pole gap at `70.00`, explicitly naming a **5-jet low contact bank** as the #1 fix.
   - Yet four days earlier, `2026-12-13_neon-koala7078-bridge-511-4099` **already kernel-proved `Box₅` (`Jet4`, crossing `2,825 → 3,052` even at `70.78`!)** and exact-DP-verified `Box₆–Box₈` through `4,642`! Pairing `Box₅` with Wave-8's already-rescued `Link08` (`+196.6T`/`+26.0T`) and `6990`'s `ThreeJets`+`Pole`+`Filtered` is the fastest realistic path to breaking live `69.93` and reaching `70.00`!
2. **UNHARVESTED TRANSFER #2 — Machine-Checked Density-1 Theorem for Althöfer 2P + Adaptive Transfer to Stochastic Collatz:**
   - `AlthoferTerras.terras_exponential_decay_bound` is **already Lean 4.36.0 verified** (pure `[propext, Quot.sound]`, no `Classical.choice`!), and Study A24 pinned the exact symbolic `< 1.0` crossing at `M* = 24` (`0.8246` at `M = 28`). Building one **adaptive variable-depth cover** (splitting stubborn residues to `m = 24..28`, stopping ~75% at `m = 12..20`) directly produces a **machine-checked Density-1 theorem** for Althöfer's game.
   - That exact adaptive variable-depth stopping architecture simultaneously breaks the **uniform-depth exponential precision wall** $\Omega(\sqrt{K} 2^{0.0132K})$ that stalled Stochastic Collatz!
3. **UNHARVESTED TRANSFER #3 — Complete `arxiv-2601.12451.R2.H1.lean` (~40 Lines Left) & Formalize Switching `R3.H2.R1.H1`:**
   - `lts-upper/arxiv-2601.12451.R2.H1.lean` already proved `vector_sum`, `vector_weight`, `vector_lines`, and `sum_along`, stopping ~30–50 lines short of closing `OMA.solution : H1`!
   - Likewise, `opg-switching-reconstruction-conjecture.R3.H2.R1.lean` is Lean `4.33.1` verified (`lint` + `OMA guard: ok`), and its child `H1` is already proved on paper via the short invariant-matrix argument (`Span.md` §3). Formalizing `H1` + porting `Switching-Bound.txt` (`|U| \ge 2^{k+1}`) and `WREATH_ANALYSIS.md` Thms 2–3 onto `SwitchingMasks.lean` are clean, high-yield Lean wins.

### B. The Two Missing Grand Unifying Theorems

4. **MISSING GRAND THEOREM #1 — Group-Equivariant & Quotient-Restricted Legal-Mask Budget (`Book I + III + V + VI + VII + VIII`):**
   - Look at where **every single hard frontier** in Gnomon stalls today:
     - **Switching:** single-vertex masks inside a $K$-orbit are illegal (`SwitchingMasks.lean` / `WREATH_ANALYSIS.md`).
     - **ERC:** card masks must be unlabeled invariants of edge-degree $< m$ (`Marked.md`, `ERC.md`, `Flows.md`).
     - **KoalaBear `70.42`:** polynomial germs $f_\gamma(x)$ are far more rigid than generic scalar coordinates (`k42-matroid` / `OpenLemmaBPP`).
     - **Relational / Neural Data Modeling:** Regime-2 cross-channel alignment is NP-hard (`Thm 8–9`), while generic cuts obey `q_*(b; \ell)` (`Thm A.3`).
   - **What is missing:** A single unifying **Equivariant Legal-Mask & Saturated-Core Theorem** combining `Budget.lean` + `Price.lean` + `Superposition.lean` + `SwitchingMasks.lean` + `Thm A.2–A.3` — giving exact algebraic and statistical ($p$-moment) budgets when masks are restricted to an invariant algebra $\mathcal{M}^G \subseteq K^X$ (with explicit fractional-packing duals when essentiality fails).
5. **MISSING GRAND THEOREM #2 — General Integrality / Realizability Lifting Principle (`Linear Kernel vs. Few-Orbit Realizability`):**
   - Four independent tracks hit the exact same barrier: ERC (`P_4 \sqcup P_8` dim-11 linear vs 0 two-orbit; Box 2A `N = 6,328` common-FDS linear falsifier vs 2-orbit collapse), Switching (abstract even-swap group vs graph realizability), $\mathbb{F}_{97}$ cubics (pairwise cycle-LP `126.53` uniform mixture vs $K_5$–$K_7$ clique covers `121`), and Deck Mixtures (5-vertex fork vs quadratic `T(X)`).
   - **What is missing:** A unified theorem formalizing *which* higher-order / multi-site lift (quadratic energy, $k$-clique coboundaries, `(SPS)` local surgery, or `Mark-Union Quotient Pinch`) collapses a multi-orbit linear mixture kernel onto its realizable integer/two-orbit core — plus applying that exact pattern to:
     - **ERC Priority 3 (`exp50` Multigraph `(MSPS)` + `exp51` Masked `(SPS)`):** currently scripts only, no written papers yet — directly attacks Regime 2 multigraphs and Regimes 3–4 masked bridges!
     - **$\mathbb{F}_{97}$ `121 → ≤ 105`:** upgrading $K_7$ B&B tail bounds with precomputed $W_3/K_4$ tails unlocks exact $K_8/K_9$ dual column generation across all `14,448` dihedral orbits.
     - **KoalaBear `70.42/70.43`:** proving the Multi-Mark `Mark-Union Quotient Pinch` ($L = 6..9$ marks out of $2.73\times 10^{17}$) to discharge `OpenLemmaBPP` and kill the integrable non-liftable surface (`K1`/`K2`) obstruction!

### C. Immediate Verification, Patch & Formalization Gaps

6. **Immediate Unpatched Bugs & Referee Debt (Fix in < 1 Day):**
   - Patch the **two `FALSE`/overstated `Gap.md` scope sentences** in `CONSECUTIVE_CLOSURE.md` §1 line 20 and `TIGHT_DIAGONAL_CLOSURE.md` §1 line 19 (and `DIRECTED_ARM_CLOSURE.md` Corollary + R2 addendum), plus note connectedness of $C$ is unused.
   - Patch *The Geometry of Missing Information* p. 50 (`m ≥ 3` → `m ≥ 4`) and *Activation Probes* p. 15 (add the omitted TREC bag baseline `424 vs 421, p=0.76` and MNIST 1px shift `926 vs 925`).
   - Run hostile clean-context referee audits on the **two unrefereed ERC drafts** (`BOX1_SIGNED_CORES` #24 and `COMMON_FDS_FALSIFIER` #25) and send `DIRECTED_ARM_CLOSURE.md` for external review.
   - Close out the two tiny loose operational items: `2026-12-16_gnomon-ternary-quartic` (aborted empty `.RUN_LOCK`), and confirm whether `gnomon-collatz-1213` was already deleted alongside today's verified build host VM cleanup.
7. **High-Leverage Lean 4 Formalization Targets:**
   - **ERC:** Formalize the streamlined **Regime 1 closure** (`#4 → #5 → #11 → #18 → #19 → #22 → #23`, zero external dependencies!) and Single-Leaf P1/P2/Directed-Arm (reusing `OrdinaryIsolatedMark.lean`'s zero-Mathlib `EdgeDeckEq` / Kelly / `opposite_repair` library!).
   - **Signal / Neural / Circuit Core:** Extend `Price.lean` & `Superposition.lean` with Lean proofs of `Thm 12–13` (Local Private-Cut Schur), `Thm 16` & `Thm A.2–A.3` (Saturated-Core Stable Dilworth), `Thm 17` (`172/243` ternary minimax), `MMA.1–MMA.2`, and `P.1–P.3` / `EEG.1` (Target Erasure Distance = graph edge connectivity).
   - **Legal Multipliers Beyond Essentiality:** Formalize Rado's transversal proof of $\Delta(n, s)$ and general non-essential fractional/integer duality beyond `Superposition.lean`'s $k = 3$ witness.
8. **Algorithmic & Theoretical Gaps in Book III–V Analytics:**
   - **Polynomial-time `q_*(b; \ell)`:** Replace current $O(2^k)$ subset enumeration with submodular minimization / matroid intersection on $F_b(S)$.
   - **Non-Gaussian / Discrete-Sign Small-Ball Constants:** Extend Gaussian Stable Dilworth (`Thm 15–16`, `Thm A.3`) to deterministic and discrete-sign activation banks (`even30`, `odd36`) and optimize conditioning at `35–40` rows (replacing unoptimized random banks).
   - **SDP / Nuclear-Norm Relaxation for NP-Hard Engineered Regime-2 Cancellation (`Thm 8–9`)** with dual certificates.
   - **Multi-Anchor / Piecewise-Local MMA:** Today's live GPT-2 L5/L10 failure (`-105%` to `-470%`) confirms `MMA.6`: single-anchor MMA diverges under query drift; any viable transformer KV-cache compressor must cluster/partition the query manifold into multiple local anchors (or combine `MMA` key initialization with multi-query `Attention Matching` value fitting!).
9. **Empirical Gaps Ready to Run Next:**
   - Finish Sprint 1 **Pilot 1 (`gpu_mma_pilot.py`)** on RoPE `Pythia-160M` (after investigating the `5.271e-4` fp16/bf16 SDPA capture check) and test multi-anchor MMA vs `attn_topk` / `attn_match_2026`.
   - Scale **Pilot 2 (`EEGMMIDB`)** to quarantined volunteers `S011–S109`, multi-target CSP/filter-bank contrasts, and combined vertex + edge fault models.
   - Test **Hybrid WSP (`trained level + authored response`)** on a *second* untouched non-saturating regression dataset (concrete was a single textbook-prior task), fix PubMedQA's `"maybe"`-destroying accuracy selector to macro-F1, and add cross-stage logit calibration for sequential vision WSP.
10. **Knowledge-Base & Public Repo Synchronization Gap:**
    - `internal theorem catalog` is frozen at **Dec 12 (`A363`)** and `internal technique ledger` is frozen at **Dec 10 (`TL-037`)** — missing **100% of Dec 13–17** (all 8 `gnomon-public` preprints, 30+ Lean files, 23+ audited ERC papers, and all Signal/Neural/Circuit theorems).
    - `LocalSymmetry/gnomon-public` stops at `3546ed5` (Dec 16 `legal-probes`). Next public releases should package (a) the corrected `OrdinaryIsolatedMark.lean` + refereed Single-Leaf/Regime-1 ERC papers, (b) `Superposition.lean` + `SwitchingMasks.lean` + `Deck.lean`, (c) the Signal/Neural/Circuit theory + `EEGMMIDB` pilot, and (d) add Vör's recommended **Empirical-Claim Form** (`SEEN-DIAGNOSTIC` / `FRESH-ONCE` / `NOT-TESTED` + exposure stratification) to preflight checks.

---

## QUICK-REFERENCE REPOSITORY ARCHITECTURE

*(Full directory-by-directory catalog in `REPO_NAVIGATION_MAP.md`; full theorem & Lean audit tables in `MASTER_THEOREM_INDEX.md`.)*

1. **Public GitHub (`LocalSymmetry/gnomon-public`, verified through `3546ed5`):** 8 published preprints — `edge-reconstruction-rank-three`, `promptable-invariants`, `three-vertex-types` (11 Lean mods), `invisible-tensors` (`Filtered.lean`), `movable-isolates` (`BlankLift.lean`), `alternating-columns` (`Propagation.lean`), `nonlinear-kernels` (`Kernels/Budget/Signs.lean`), `legal-probes` (`Price.lean`, `even30.json`).
2. **Private Circuit Guide Repo (`our companion circuit-engineering archive`, `ad6ce82`):** `docs/CIRCUIT_ENGINEERING.md` v2.2 (with mandatory admissible-input recovery design rule).
3. **Private Teaching Guides & Software Kits (`gnomon-{tensor,activation,iwsp}-guide*` & `Gnomon-*`):** 60-page *The Geometry of Missing Information* (`HTML/PDF`), 16-page *Activation and Combined Probes* (`HTML/PDF/ZIP`), `Gnomon-iWSP-Probes` (1-error NumPy), `Gnomon-iWSP-Two-Errors` (2-error NumPy + axiom-free `Recovery.lean`), `Gnomon-Cylinder-Verification`, `Gnomon-Switching`, `Gnomon-ERC-Clarification`, and `Gnomon-Checkpoints/2026-12-16/` (`108 MB` + `111 MB` replay snapshots).
4. **Dec 17 Frontier Workspaces (`2026-12-17_*`):**
   - `2026-12-17_erc-projects45/` (24 papers, 22 refereed `SOUND`, Regime 1 100% closed, 2 new drafts) + `2026-12-17_erc-astra63-guidance/` (`DIRECTED_ARM_CLOSURE.md`) + `2026-12-17_erc-fable-assist/` (`OrdinaryIsolatedMark.lean`, `CONSECUTIVE_CLOSURE.md`, `TIGHT_DIAGONAL_CLOSURE.md`) + `2026-12-17_erc-review-{claude-fable-5-2,gemini-4-neon-xhigh}/`.
   - `2026-12-17_signal-theory-data-modeling/` (`SIGNAL_THEORY_DATA_MODELING.md`, 20 theorems, 6-suite lab) + `2026-12-17_neural-signal-discovery-theory/` (`NEURAL_SIGNAL_DISCOVERY_THEORY.md`, `51/51` + `46/46` + `0/18` lab) + `2026-12-17_gnomon-circuit-construction-sprint1/` (`THEOREM_MMA_AND_TARGET_DISTANCE.md`, Track 1 `6/6`, real `EEGMMIDB` `120/120`, live GPT-2 MMA kill-gate check).
   - `2026-12-17_neon-k7042-wave{2,3,4,7,8}/` (`Theorem A1`, `69.94` exact 15–20 pole wall, `70.00` `Link08` rescue) + `2026-12-17_gnomon-guide-check/` (independent guide verification + `30 vs 40` conditioning discovery).
