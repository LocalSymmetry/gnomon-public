# GNOMON NOVELTY, PRIOR-ART CREDITS & SCOPE CHARTER
## Explicit Priority Boundaries, Mandatory Citations, Non-Claims, and Held-Out Drafts

**Date:** 17 December 2026 · **Authors:** LocalSymmetry / Gnomon  
**Companion Treatise:** [ELEMENTS_OF_GNOMON.md](ELEMENTS_OF_GNOMON.md) · [Repository Home](README.md)  
**Epistemic Note:** Prior-art comparisons below were compiled from indexed literature metadata, abstracts, public preprints, and repository records; full-text verification is noted explicitly wherever a claim depends on exact theorem wording in paywalled venues.

---

## SECTION 1 — TIER A: FLAGSHIP CLAIMABLE CONTRIBUTIONS ("WHAT WE MADE & CAN CLAIM")

*Zero anticipating prior art found across all eight hostile lanes. Every claim below includes its exact verification tier, mandatory credit to neighboring literature, and publication-safe wording.*

### Claim A1 — Stable Dilworth Truncation ($N_s^{(p)}$), Saturated-Core Critical Exponent ($q_*(b; \ell)$), Algebraic–Stochastic Collapse ($d_\ell(A_b) \stackrel{\text{a.s.}}{=} q_*(b; \ell)$), & Target-Priced Bipolar EEG Montage Synthesis
- **Books / Artifacts:** Books III–IV; `2026-12-17_signal-theory-data-modeling/SIGNAL_THEORY_DATA_MODELING.md`, `2026-12-17_neural-signal-discovery-theory/NEURAL_SIGNAL_DISCOVERY_THEORY.md`, `2026-12-17_gnomon-circuit-construction-sprint1/{THEOREM_MMA_AND_TARGET_DISTANCE.md, eeg_montage_pilot.py, results_eeg_pilot.json}`.
- **Verification Tier:** `[T2: REFEREED]` + `[T5: EMPIRICAL]` (`1,493,940` 4-deletions; `51/51` + `46/46` + `0/18` lab; real PhysioNet `EEGMMIDB` 10 volunteers `120/120` vs `28/120`).
- **Mandatory Prior-Art Credits (Do NOT claim these pieces):** Classical Dilworth truncation (Lovász 1977; Frank–Tardos 1988; Schrijver 2003 Ch. 48 Thm 48.2), Principal Partition $S_*$ maximizing $b(S) - r(S)$ (Fujishige 2005; Narayanan 1997), deterministic UEP separation vector / power-grid security index $d_\ell(A) = \min_{\ell^\top v \ne 0}|\operatorname{supp}(Av)|$ (Dunning–Robbins 1978; Sandberg–Teixeira–Johansson 2010; Hendrickx et al. 2014 IEEE TAC), and graph relative estimation $R_{\mathrm{eff}}(a, b)$ (Barooah–Hespanha 2008).
- **Safe-to-Claim Wording:**
  > *"We prove the first exact inverse-moment phase-transition theory for subspace-constrained Gaussian measurement banks $A^\top A = \sum_j \sum_{i=1}^{b_j} g_{j,i} g_{j,i}^\top$: (i) uniform $p$-th inverse-moment stability under $s$ adversarial erasures is governed by the Stable Dilworth Budget $N_s^{(p)} = \max_\pi \sum_{T \in \pi}(c(T) + s + \lfloor p \rfloor)$ (explaining the `30 → 35 → 40` identifiability / finite-mean / finite-variance transition); (ii) for a single target functional $\ell$, naive subsystem max-min is strictly non-tight (Obstruction A.1), and the exact critical integrability exponent is $q_*(b; \ell) = 1 + F_b(S_*) - \max_{R \subseteq S_*, \ell \notin W(R)} F_b(R)$, with a genuine $t^{-2}\log t$ orthogonal-helper tail correction at $h = 1$; (iii) combinatorial target erasure distance equals the stochastic moment exponent almost surely, $d_\ell(A_b) \stackrel{\text{a.s.}}{=} q_*(b; \ell)$, collapsing worst-case $s$-erasure stability to $\max\{q_* - s, 0\}$ and equating the random-conductance $R_{\mathrm{eff}}(a, b)$ finite-moment threshold to edge connectivity $\lambda_G(a, b)$; and (iv) translating this to differential EEG acquisition (`EEG.1`) yields equal-channel-count bipolar montage graphs surviving `120/120` vs `28/120` 2-channel (edge) dropouts on real PhysioNet `EEGMMIDB` (explicitly distinguishing bipolar-channel/edge dropout from physical electrode/vertex dropout)."*

### Claim A2 — First End-to-End Lean 4 Formalization of a Nontrivial ERC Theorem + New Single-Leaf ERC Families
- **Books / Artifacts:** Book VI-B; `2026-12-17_erc-fable-assist/{OrdinaryIsolatedMark.lean, CONSECUTIVE_CLOSURE.md, TIGHT_DIAGONAL_CLOSURE.md}`, `2026-12-16_gnomon-erc-fibres/Closure.md`, `2026-12-17_erc-astra63-guidance/DIRECTED_ARM_CLOSURE.md`.
- **Verification Tier:** **`[T1: LEAN]`** for `OrdinaryIsolatedMark.lean` (3,381 lines, pure Lean 4.36.0, 0 Mathlib, 0 `sorry`, standard axioms); **`[T2: REFEREED]`** for `CONSECUTIVE_CLOSURE.md` & `TIGHT_DIAGONAL_CLOSURE.md` (clean-context internal + two external referees); **`[T2*]`** for `DIRECTED_ARM_CLOSURE.md` (internal referee `SOUND AFTER STATED FIXES`, 3 fixes applied; external review pending).
- **Mandatory Prior-Art Credits & Pre-Release Patch:** Cite Bondy (1969) + Greenwell (1971) (separable without endvertices), Myrvold–Ellingham–Hoffman (1987) (bidegreed), Ellingham–Pyber–Yu (1988) (claw-free), and **Eonwoo Yoo (Nov 29, 2026, Palomar `PALOMAR-2026-11-29-000053`)** who proved *Kelly's vertex tree-reconstruction theorem* in Lean 4 (so claim first Lean 4 formalization of a nontrivial **Edge Reconstruction** theorem, NOT graph reconstruction overall!). Patch the two `Gap.md` scope sentences in `CONSECUTIVE_CLOSURE.md` §1 L20 & `TIGHT_DIAGONAL_CLOSURE.md` §1 L19 before release.
- **Safe-to-Claim Wording:**
  > *"We prove a local single-leaf edge-reconstruction theorem for arbitrary cores $C$ ($\delta(C) \ge 2$) when the unique leaf attaches at a vertex $v$ with $d_C(v) \ge 3$ and $N_C(v) \subseteq B$ (without bivalent independence, degree gaps, or global density bounds) and deliver the first sorry-free end-to-end Lean 4 formalization (`OrdinaryIsolatedMark.lean`, 3,381 lines, zero Mathlib) of a nontrivial theorem toward Harary's Edge Reconstruction Conjecture. For leaves attached at a bivalent vertex $v \in B$ ($N_C(v) = \{p, q\}$, $A = d_C(p) \ge 5$, $|N_C(p) \cap B| \ge 3$), we further establish new parametric ERC closures covering all $Q \ne A - 1$, all off-diagonal $Q = A - 1$ cases, and the asymmetric tight diagonal."*

### Claim A3 — Althöfer Two-Player `3n ± 1` Game: First Structural Partial-Progress Theory & 15/15 Pure-`Init` Lean 4.36.0 Formalization
- **Books / Artifacts:** Book IX; `2026-12-13_althofer-2p-3n1/` (`15/15` pure-`Init` Lean 4.36.0 modules, `194` `.lean` files, `27,858` certs, `REPORT.md`).
- **Verification Tier:** **`[T1: LEAN]`** (standard axioms; `AlthoferTerras` uses only `[propext, Quot.sound]`, zero `Classical.choice`).
- **Mandatory Prior-Art Credits:** Ingo Althöfer (ACG 2023, LNCS 14528, pp. 123–132; `althofer.de/collatz-prizes.html`, PPL 119 still Verified Open), Michael Hartisch ($n < 10^6$ / $10^9 - 1$ retrograde computation), and Terras (1976) / Everett (1977) (2-adic cylinder method adapted in `AlthoferTerras`). Check LNCS 14528 pp. 123–132 full text to verify Althöfer did not mention the mod-8 $SG=GS$ remark.
- **Safe-to-Claim Wording:**
  > *"For Ingo Althöfer's open two-player $3n \pm 1$ game (ACG 2023, LNCS 14528; PPL 119), we establish and machine-verify in 15 pure-`Init` Lean 4.36.0 modules the first structural theory: the mod-8 Grand Trichotomy (`3/8` $SG=GS$, `3/8` $S^2=SG$, `2/8` Seam), a `60.61%` universal $\min(D)$-exclusion cover (`AlthoferSixtyCover`), a `29.90%` unconditional multi-step forced-descent cover (`AlthoferForcedDescentCover`), the Global Escalator Reduction (`pureDW_non_escalator_implies_no_draws`), and a pure-`Nat` Terras-style adaptation (`AlthoferTerras`, $M^* = 24$, `0.8246` at $M = 28$)."*

### Claim A4 — Stanley's Switching Reconstruction ($4 \mid n$ Open Regime): Masked-Deletion Algebra, Support Doubling, Binary Span & Group/Wreath Closures
- **Books / Artifacts:** Book VII; `2026-12-16_neon-switching-imprimitive/{SwitchingMasks.lean, WREATH_ANALYSIS.md}`, `2026-12-16_gnomon-lts-swsubmit/opg-switching-reconstruction-conjecture.R3.H2.R1.lean`, `2026-12-16_gnomon-lts-sw-next/Switching-Bound.txt`, `2026-12-16_gnomon-switch-{recon,pairs,close,powers}/`.
- **Verification Tier:** **`[T1: LEAN]`** for `Deck.lean` (Stanley $4 \nmid n$), `R3.H2.R1.lean` (Lean 4.33.1 + `lint`), and `SwitchingMasks.lean` (28 theorems, exact masked-deletion algebra + imprimitive block-occupancy contiguity); **`[T3: DRAFT]`** for $|U| \ge 2^{k+1}$, span $\ge k+3$, primitive $n \ge 92$, pair-primitive $n \ge 76$, and wreath $b \ge 95$.
- **Mandatory Prior-Art Credits:** Stanley (1985, *JCTB* 38 — owns $4 \nmid n$ mathematically), Ellingham (1996, *JCTB* 66 — folded-cube spectral method), Krasikov–Roditty (1987, 1992), Ellingham–Royle (1992), and **Patrick Niesink (2010, uOttawa M.Sc. thesis — already verified $n = 8$ AND $n = 12$ exhaustively; NEVER claim `OrderEight.py` as new!)**. Check full text of Niesink (2010) and `arXiv:2611.05342`.
- **Safe-to-Claim Wording:**
  > *"Alongside the first Lean 4 formalizations of Stanley's $4 \nmid n$ theorem (`Deck.lean`), the $4 \mid n$ split (`R3.H2.R1.lean`), and an exact masked-deletion hypercube algebra with imprimitive block-occupancy contiguity (`SwitchingMasks.lean`), we establish new obstructions for the open $4 \mid n$ regime: component-wise support $|U| \ge 2^{k+1}$, binary span $\ge k + 3$ ($n \ge 12$), and switching-reconstructibility for graphs with primitive ($n \ge 92$), pair-primitive ($n \ge 76$), or imprimitive double-non-alternating wreath ($b \ge 95$) two-graph automorphism groups."*

### Claim A5 — Three Unmarked Vertex-Deletion Types for Trees (Multiplicity-Free Subset Reconstruction)
- **Books / Artifacts:** Book VI-B; `gnomon-public/preprints/three-vertex-types/` (`2026-12-13_gnomon-three-public/`, 11 Lean 4.33.0 modules + paper proof).
- **Verification Tier:** **`[T1: LEAN]`** for 11 modules (`Ten.exact_three`, `Six.classify_double_star`, `Sharp.sharp`, etc.) + **`[T3: DRAFT]`** for end-to-end `TreeTheorem` + **`[T4]`** (`1,346,022` trees through $n = 20$).
- **Mandatory Prior-Art Credits:** Must prominently contrast **multiplicity-free type subsets** against Harary–Lauri (1988, multiset $\operatorname{crn}(T) \le 3$, conj. $\le 2$), Myrvold (1990, multiset $\operatorname{rn}(T) = 3$), Manvel (1970, 1976, *full* set-deck), Barrus–West (2010, same 6-vertex $B_{2,2}$ culprit for $\operatorname{drn}$), Welhan (2010), Krasikov–Roditty–Thatte (2024), and Eonwoo Yoo (Nov 2026, Lean 4 Kelly full-deck tree theorem).
- **Safe-to-Claim Wording:**
  > *"Strengthening Manvel's (1970, 1976) full set-deck reconstructibility of trees to bounded subsets and separating multiplicity-free types from Harary–Lauri's (1988) and Myrvold's (1990) multiset reconstruction numbers, we prove (and formalize the extremal witnesses, small-order classifications, and structural reductions in 11 Lean 4 modules) that every finite tree is uniquely determined among trees by a set of at most $3$ unmarked vertex-deletion types (ignoring multiplicities), except for the unique $6$-vertex proper set-deck containment $\mathcal{SD}(B_{2,2}) \subsetneq \mathcal{SD}(\text{spider}(1,1,3))$, with sharpness at $n = 10$."*(Note explicitly that the end-to-end universal `TreeTheorem` remains paper-proved.)*

### Claim A6 — General ERC Box 2A Zero-Floor Theory, Affine Polar-Tensor Bounds, Two-Orbit Core Rigidity & Common Joint-Bidegree Falsifier (Outside MEH 1987!)
- **Books / Artifacts:** Book VI-A; `2026-12-17_erc-projects45/` (`#6`–`#10`, `#20`–`#21`, Draft `#25`; plus Draft `#24` on Box 1 connected bidegreed cores whose ambient graphs $G$ span $\ge 3$ consecutive degrees).
- **Verification Tier:** **`[T2: REFEREED]`** for `#6–#10, #20–#21`; **`[T3: DRAFT]`** for `#24` & `#25` (MUST referee before public release!).
- **Mandatory Prior-Art Credits:** Explicitly credit Myrvold–Ellingham–Hoffman (1987) for standalone bidegreed / no-three-consecutive-degrees ERC (never claim Regime 1's theorem statement as new — see Section 4!), Krasikov–Roditty (1990), and check `itsdavis.com` dating on minimum-degree core framing.
- **Safe-to-Claim Wording:**
  > *"For graphs whose global degree sequence contains three or more consecutive integers (strictly outside Myrvold–Ellingham–Hoffman 1987), we develop a zero-floor Box 2A theory establishing the $G[L]$ star-forest structure, complete No-Pure closure, Overlapping-Face Annihilation `(OFA)`, all-$d$ affine polar-tensor spanning bounds ($N \le 2r + 1$ at $d = 1, q = r + 1$), and Two-Orbit Core Rigidity (closing all $d = 1$ dominated bidegreed Box 2A cores), alongside a `Sym(V)`-free real-linear Short-Path Interior Surgery `(SPS)` framework that eliminates all odd $\rho \ge 5$ directly on real edge-deletion kernels [and, once Drafts `#24–#25` pass hostile refereeing: closes connected $\{r, r+1\}$-bidegreed Box 1 high cores with $\ge 3$ consecutive ambient degrees and exhibits an explicit $N = 6{,}328$ common joint-$(x,y)$-bidegree linear falsifier]."*

### Claim A7 — Sharp Single-Orbit Realizability Thresholds (`BlocksOrbitRigidity.lean`, `Threshold.md`) & Two-Path Linear-vs-Realizability Separation (`Trees.md`, `TwoPaths.md`)
- **Books / Artifacts:** Book I; `2026-12-15_erc-m1-orbit-rigidity-lean/BlocksOrbitRigidity.lean` (4,951 lines pure Lean 4.36.0), `2026-12-15_gnomon-blocks-referee/Threshold.md`, `gnomon-public/preprints/invisible-tensors/{Trees.md, TwoPaths.md}`.
- **Verification Tier:** **`[T1: LEAN]`** (`BlocksOrbitRigidity.lean`); **`[T2: REFEREED]`** (`Threshold.md`); **`[T3: DRAFT]`** (`Trees.md`, `TwoPaths.md`).
- **Safe-to-Claim Wording:**
  > *"We prove sharp single-orbit realizability thresholds for erasure-zero equivariant tensors—$k \ge r$ with canonical $(b+1)$-bin rigidity at equality for even-width blocks (`BlocksOrbitRigidity.lean`, 4,951 lines pure Lean 4.36.0) and $k \ge r + b - 2$ for unordered one-hub branches (`Threshold.md`)—strictly separating single-orbit realizability from classical Schur–Weyl linear bounds. On graph deletion kernels (`Trees.md`, `TwoPaths.md`), we classify single trees ($P_4$ only) and exhibit a sharp linear-vs-two-orbit separation on $P_p \sqcup P_q$ ($\dim 315$ on $P_4 \sqcup P_5$ and $\dim 11$ on $P_4 \sqcup P_8$, yet two-orbit realizable iff $p = q = 4$)."*

### Claim A8 — Exact Finite-Sample $e$-Sparse $\ell_1$ Conflict-Cover Minimax Risk `172/243` & Sharp Single-Gate ReLU/Weak-ReLU $k$-Parity Correlation Constant
- **Books / Artifacts:** Book II; `2026-12-17_signal-theory-data-modeling/SIGNAL_THEORY_DATA_MODELING.md` (Thm 17), `gnomon-public/preprints/nonlinear-kernels/Nonlinear-kernels.md` (§4).
- **Verification Tier:** **`[T2: REFEREED]`** + **`[T4]`** (`err = 0.0` exact rational verification; 4,205 breakpoint checks).
- **Mandatory Pre-Release Checks:** (1) Compare `172/243` explicitly against the **1-trimmed midrange** $\frac{1}{2}(Y_{(2)} + Y_{(4)})$ in addition to the sample median `212/243`, and cite Huber (1968), Donoho (1994), Chen–Gao–Ren (2018), Bhagoji et al. (2019), and Pydi–Jog (2020); (2) Check full appendices of Barak et al. (2022, `arXiv:2207.08799`) and Hsu et al. (2021) for the exact ReLU parity constant $\frac{1}{2^{k-1}\sqrt{k}}\binom{k-2}{\lfloor(k-2)/2\rfloor}$.

### Claim A9 — $\mathbb{F}_{97}$ Five Cubics (`Five.lean`), Scalar 1-Line Reduction ($L \ge 1,469 \to N_f \le 105$), & `126.53 → 121` $K_5$–$K_7$ Capped Clique-Cover Breakthrough
- **Books / Artifacts:** Book VIII; `2026-12-13_gnomon-list-span/Five.lean`, `2026-12-16_gnomon-puzzle-transfer/Scalar.md`, `2026-12-16_neon-f97-cubic-cycles/REPORT.md`.
- **Verification Tier:** **`[T1: LEAN]`** (`Five.lean`, `checkFive` axiom-free) + **`[T3/T4]`** (exact certificates on `906,192` 6-sets & `R_534`/`R_13334`).
- **Mandatory Prior-Art Credits:** Cite Cassuto–Bruck (2004), Shangguan–Tamo (STOC 2020), and Guo–Li–Shangguan–Tamo–Wootters (FOCS 2021) for the conceptual paradigm of beating pairwise Johnson bounds with higher-order graph structure; claim the concrete $\mathbb{F}_{97}$ machine-verified witness, 1-line reduction, exact `126.53` edge-marginal no-go barrier, and `121` $K_5$–$K_7$ capped clique-cover breakthrough.

### Claim A10 — KoalaBear IRS New Theoretical Lemmas & Higher Concrete Soundness (`Theorem A1`, `IntegerIncidence.lean`, `FilteredMinors.lean`, `Box₅`–`Box₈`, `70.42/70.43` & `70.78`)
- **Books / Artifacts:** Book VIII; `2026-12-17_neon-k7042-wave{2,3,4,7}`, `2026-12-13_neon-koala7078-bridge-511-4099`, `2026-12-13_gnomon-{integer-incidence,soundness-support}`.
- **Verification Tier:** **`[T1: LEAN]`** (`7/7` Lean 4.36.0 modules reducing `70.42/70.43` to `OpenLemmaBPP`; standalone `Box₅`, `IntegerIncidence.lean`, `FilteredMinors.lean`) + **`[T2/T3]`** (Wave-7 `Theorem A1` $3\deg X \le D\deg S$).
- **CRITICAL PRIORITY BOUNDARY:** **NEVER claim "first above 70 bits on KoalaBear"!** Cite `better.codes` `69.93`, Jeronimo (`arXiv:2609.05870`), Brakensiek et al. (`arXiv:2609.08005`), and **Jonas Hertner (`hexagon:2612.00949v1`, `2612.01155v2`, `2612.02408v1`, Dec 9–15, 2026)** who cleared `70.14` bits conditionally on an unformalized Appendix A surface interface. **DO claim** Wave-7 `Theorem A1` (unconditionally closing liftable 2D & non-integrable surfaces), `IntegerIncidence.lean`, `FilteredMinors.lean`, `Box₅`–`Box₈`, `TwoPoleOrder1RectLoss`, `ContactCorankPPProbe`, and the higher concrete bounds `70.42/70.43` and `70.78`!

### Claim A11 — Four Clean Specialized Novelty Claims Across Books VI–VII
1. **$\neg(\text{L-gct-199})$** (`2026-11-23_gnomon-L-gct-199-obstruction` `[T1/T2]`): Sharp $\dim_{\mathbb{C}} L \le 4$ refutation of OpenGoat `pequalnp.com` GCT conjecture on doubly centered $W_{4,5}$ *(verify live `open-goat/pequalnp-proofs` PRs before claiming first resolution)*.
2. **Integer Labelling Convex-Hull Separation** (`2026-12-13_gnomon-tensor-gluing` `[T3]`): Order-$T(k)$ convex-hull separation independent of $n$ for graphs with $k$ twin classes.
3. **Tricyclic ERC** (`gnomon-public/preprints/edge-reconstruction-rank-three` `[T1 partial + T4]`): Unrestricted connected rank-3 ERC closing the open 2-connected tridegreed $(4,3,3)$ and non-outerplanar separable-with-endvertices subclasses (explicitly crediting Manvel 1969, Giles 1974, Bondy 1969, and MEH 1987; note `RankThreeERC` prop itself remains outside Lean).
4. **Segre Ring Second-Excess Stabilization** (`2026-12-16_gnomon-second-excess` `[T3]`): Complete classification of all $k \ge 3$ Segre formats stabilizing at $N+2$ (6 formats) and conic-ring filtration of thin $(2,2,t)$ — **explicitly crediting Caius Folkerts (`github.com/caiusdfolkerts/research/.../singular_vector_spans/paper.pdf`)** for first excess / membership / $k \ge 4e$ and Turatti–Ventura (`arXiv:2605.22118`)!

---

## SECTION 2 — TIER B: STRONG NOVEL EXTENSIONS & FIRST LEAN 4 FORMALIZATIONS

*Prior art exists on classical or neighboring statements; claim ONLY the exact verified delta below.*

| # | Book | Contribution | Exact Claimable Delta | Mandatory Prior-Art Citation |
|---|---|---|---|---|
| **B1** | I | `Filtered.lean` + `weighted_bound` | First Lean 4 formalization of multilevel tensor distance & rank-1 rigidity + arbitrary legal-relation shortened-slice bound | Blokh–Zyablov (1974), Zinoviev (1976), Imai–Fujiya (1981), Wei–Yang (1993), Roth (2006) |
| **B2** | I | `BlocksCriterion.lean`, `Propagation.lean`, `Orbit.lean`, `Coupled.lean` | Complete iff M1 coloring criterion over arbitrary `LinOrdCommRing R` + first Lean 4 formalizations | Schur–Weyl, Schensted (1961), Maliakas–Stergiopoulou (2025), ACKR (1989) |
| **B3** | I | `Structure.md` ($5\cdot 2^{t-2}, 3\cdot 2^{t-1}$), `Factor.md` ($r \le 4$), `Graphs.md` ($2^{m+1}$), sharp box prompt thresholds | Real-valued non-simple support-gap extension; position-intransitive $r \le 4$; doubling $2^m \to 2^{m+1}$; sharp box-family thresholds | Kasami–Tokura (1970), Hwang (1986), Ghorbani et al. (2020), Valyuzhenich (2024), Lovász (1972), Müller (1977), Alon (2003, 2009) |
| **B4** | II | `Kernels.lean` (17 decls) + SwiGLU $D_v=0, M_2=0$ + Prop. II.3 nullity + `Signs.lean` + `Recovery.lean` (11 axiom-free decls!) | First Lean 4 formalizations (`Kernels.lean`, `Signs.lean`, axiom-free `Recovery.lean`), unbiased SwiGLU/GEGLU kernel & Prop. II.3 nullity, 2-stage ReLU error-correcting circuits | Leshno et al. (1993), Pinkus (1999), Bach (2017), Basri et al. (2019), Yang–Salman (2019), Berlekamp (1968), Fawzi–Tabuada–Diggavi (2014), Ovchinnikov (2002) |
| **B5** | III | `Budget.lean`, `Price.lean`, `Superposition.lean` + `even30.json` + $O(n^{-3/2})$ floor obstruction | First Lean 4 formalizations of matroid union, Dilworth truncation, & CS/Naimark duality (all absent from Mathlib4); $K^3$ fractional gap (`7 < 15/2 ≤ 8`); 30-row 9-term bank; Parseval $O(n^{-3/2})$ ceiling | Edmonds (1968/1970), Lovász (1977), Schrijver (2003 Thm 48.2), Dau–Song–Yuen (2014), Cahill–Casazza (2019 Prop. 3.7), Fickus–Mixon (2012) |
| **B6** | IV | **Regime-2 Cross-Channel Cancellation Dichotomy (`Thms 7–10`)** | Poly-time generic rank test ($R_H(b)=R(b)$) vs Set-Cover NP-hard engineered $\min \sum \operatorname{rank}(Z_j)$ + factor-2 post-fault penalty | Classical polymatroid / interference-alignment / ICP (Peters 2016) / DML (Chernozhukov 2018) context |
| **B7** | V | **Partial-Parent SwiGLU Geodesic Curvature (`-6c_2 α`) & $k$-Way Binding Fidelity Debt (`∏ α_j^{-2}`)** | Imperfect-parent curvature & multiplicative $k$-way attenuation *(subject to full-text check of Akash Kumar `arXiv:2609.39408`)* | Ben Arous et al. (2021), Abbe et al. (2022, 2023), Nichani et al. (2023), Kumar (2026 `arXiv:2609.39408`) |
| **B8** | V | **Unit-Normalized Env-Gradient Agreement (`Thm S.1`, `Obstruction S.1`)** | Zero-Hessian linear-time per-env second-moment normalization ($\partial\delta_e/\partial a \equiv 0$), same-sign rate $C_{\mathrm{env}}$, coupled-Hessian ceiling, & 4th-moment breakdown | Pezeshki et al. (2021), Koyama–Yamaguchi (2020 IGA), Shi et al. (2021 Fish), Ramé et al. (2022 Fishr) |
| **B9** | V | **Local `MMA.2–5, 7` Rank Price ($1 + \operatorname{rank}(C_{vk})$) & `SAFE` Neural Pitman Head** | Exact local virtual-slot rank price + zero-param simplex SVD + negative GPT-2 L5/L10 diagnosis; empirical neural Pitman parameterization `SAFE` (`-72.1%` outlier MSE) | Zweiger et al. (`arXiv:2602.16284`), Jiang–Jin (`arXiv:2603.27819`), **Liu et al. (`KVSlimmer`, `arXiv:2603.00907`)**, Pitman (1939), Lehmann–Casella (1998 Ch. 3), Kagan–Linnik–Rao (1965/1973) |
| **B10** | VI | **Clique Deck-Degree `0/1/2`**, `Conditional.lean` (`T(X)`), **Pendant-Parity `> 18a/11`**, `Rank.md` & `Challenge.md`, Regime-1 `(SPS)` method | Exact polynomial deck-degree trichotomy & $a+b<m$ sharpness; Lean `Conditional.lean`; `> 18a/11`, Uniform Tutte Decorated Rank falsification, Petersen-Chain Tripod; `Sym(V)`-free real-kernel proof method for MEH (1987) | Lovász (1972), Müller (1977), Mnukhin (1992), Hemminger (1969), Tutte (1979), Bollobás–Pebody–Riordan (2000), MEH (1987) |
| **B11** | VII | **`arxiv-2601.12451.R2.lean` + `Counts/Pencil.lean`**, **Projective Stabilizers** ($\gcd(r, |O_i|)=1$), **Mixed-Level OA LP Symmetry** | First Lean 4 formalization of Adriaensen's Jan 2026 cylinder reduction; exact $S_n$-stabilizer iff theorem; mixed-level $\prod A_j$ extension *(diff `arXiv:1503.03910v3`!)* | Adriaensen (`arXiv:2601.12451`), Lavrauw–Storme–Van de Voorde (2008/2010), Kollár (2018), Reichstein–Vonessen, Arquette–Bulutoglu (2016), Geyer–Bulutoglu–Rosenberg (`arXiv:1503.03910v3`) |
| **B12** | IX | **Stochastic Collatz Prize 0 Bounds**, `GCC-N2C` (`PR #147343`), `mo-506044.R1.H2` (`PR #286359`) | First rigorous quantitative hitting floors (`80.07%` / `31.94%`) & exact optima (`K*=42..91`) for Althöfer Prize 0 (PPL 116); compact 13-gate Lean cert; partial MO 506044 Lean lemma | Althöfer Prize 0, Kontorovich–Lagarias (2010), Knuth TAOCP 4A, Haaswijk–Soeken (2018/2020), Kulikov et al. (2022) |

---

## SECTION 3 — TIER C: HIGH-STAKES HOLDS & MANDATORY PRE-PUBLICATION AUDITS

*Do NOT stake public priority on these items until the exact verification gate listed below passes.*

1. **HIGHEST-STAKES HOLD — `TwoSigns.md` (`2026-12-16_gnomon-two-signs`, Odd-Characteristic Plane Minimum Distance $d(\mathcal{C}_1(2, q)^\perp) = 2q - h$):**
   - `TwoSigns.md` explicitly claims a **lower bound $d \ge 2q - h$ for ALL odd prime powers $q = p^e$** (while correctly crediting Lavrauw–Storme–Van de Voorde Thm 4.14 / Cor. 4.15 for the upper bound).
   - **Why this is huge AND dangerous:** Lane 7 confirmed that exact odd-$q$ minimum distance $= 2q - h$ is a **major open conjecture in finite geometry** (De Boeck–Van de Voorde 2022 `arXiv:2203.16129` only achieved $\ge 2p^2 - 2p + 5$ for $q = p^2, p \ge 5$, leaving a gap of $p - 5$ for $p \ge 7$; still open in Adriaensen Jan 2026 `arXiv:2601.12451`!).
   - **Mandatory Gate:** Run a clean-context **hostile referee audit** on `TwoSigns.md` (and `CubicSubfield.md` / `Cylinders.md`) line-by-line! If `TwoSigns.md` holds without any hidden gap, it is a flagship journal-grade breakthrough; if it has a gap, catching it internally prevents a high-profile retraction.
2. **Unrefereed ERC Drafts `#24` (`BOX1_SIGNED_CORES`) & `#25` (`COMMON_FDS_FALSIFIER`) + External Review of `DIRECTED_ARM_CLOSURE.md`:** Hold all priority claims until clean-context hostile refereeing produces `SOUND`.
3. **Full-Text Diff Checks Required Before Journal Submission:**
   - **Akash Kumar (`arXiv:2609.39408`, *Awakening of the Buddha*)** vs Prop. V.3 (`SwiGLU` degree-3 Hermite).
   - **Jonas Hertner (`hexagon:2612.02408v1` Appendix A & `Koala7014Cert.lean`)** vs KoalaBear `Theorem A1` / `70.42`.
   - **Geyer–Bulutoglu–Rosenberg (`arXiv:1503.03910v3`, Apr 2021)** vs `gnomon-oa-symmetry` (all 3 exceptions).
   - **Cinna Davis (`itsdavis.com`, *Minimum degrees and four-vertex paths*)** vs `erc-projects45` dates & 4-vertex-path overlap.
   - **Barak et al. (`arXiv:2207.08799`) / Hsu et al. (2021)** appendices vs Prop. II.4(2) sharp ReLU parity constant.
   - **Valyuzhenich (`arXiv:2303.10995`) / Ghorbani et al. (`arXiv:1810.02296`) / Hirao et al. (`arXiv:2611.16178`)** vs `Structure.md` real-valued support gaps.
   - **Myrvold–Ellingham–Hoffman (1987) & Krasikov–Roditty (1990)** full text vs `erc-projects45` Regime-1 proof mechanics & Box 1 Conditions 1–7.
   - **OpenGoat `open-goat/pequalnp-proofs` live commits** vs $\neg(\text{L-gct-199})$.

---

## SECTION 4 — TIER D: LANDMINES CAUGHT & MANDATORY NON-CLAIMS (`DO NOT CLAIM AS NOVEL`)

*These 14 hostile-audit catches directly prevented desk-rejections or priority errors. Cite the exact prior authors and NEVER market these statements as new theorems:*

| # | Item | Verdict | Exact Anticipating Prior Art |
|---|---|---|---|
| **L1** | **ERC Regime 1 Theorem Statement** (connected $\{\delta, \delta+1\}$-bidegreed ERC, $m \ge 4$) | **`KNOWN` (1987)** | **Myrvold, Ellingham, & Hoffman (1987)**, *JGT* 11(3):281–302 (`10.1002/jgt.3190110304`) — proves ALL bidegreed graphs AND all graphs with no 3 consecutive degrees are ERC! (Only VRC is open for $\{d, d+1\}$!) |
| **L2** | **Affine Equivariant Decomposition `N.3–N.5`** ($w_0^\top y + g(Ry)$, $g^* = -\mathbb{E}[w_0^\top\epsilon \mid R\epsilon]$; retract `PRIOR_ART_MATRIX.md` L17!) | **`KNOWN` (1939–1998)** | **Pitman (1939)**, **Girshick–Savage (1951)**, **Kagan–Linnik–Rao (1965; 1973 Ch. 7)**, **Lehmann–Casella (1998 Ch. 3)**, **Tilov (2010)**. |
| **L3** | **`mo-515645` Ordered Partitions ($n \le 52$)** | **`SUPERSEDED` (Dec 15, 2026)** | **Vamshi Jandhyala (`hexagon:2612.02557v1`, Dec 15, 2026)** — proved & Lean-4-formalized the Fubini poset Sperner property for **ALL $n \ge 1$**! |
| **L4** | **KoalaBear "> 70 bits" Headline** | **`CONTESTED` (Dec 15, 2026)** | **Jonas Hertner (`hexagon:2612.02408v1`, Dec 15, 2026)** cleared `70.14` bits conditionally on Appendix A; hidden-derivative decoding is Jeronimo (`arXiv:2609.05870`) & BCPZZ (`arXiv:2609.08005`). Claim `Theorem A1` + `70.42/70.43`/`70.78` instead! |
| **L5** | **Switching `OrderEight.py` ($n = 8$)** & Stanley $4 \nmid n$ math | **`KNOWN` (1985, 2010)** | **Stanley (1985)**, **Ellingham (1996)**, and **Patrick Niesink (2010, uOttawa M.Sc. thesis)** — already proved both **$n = 8$ AND $n = 12$**! |
| **L6** | **Adriaensen Upper Bound $2q - h$ & $q^{n-t-1}(2q - h)$** | **`KNOWN` (2008–2010)** | **Lavrauw, Storme, & Van de Voorde (2008/2010)** (Thm 4.14 / Cor. 4.15); $n \to 2$ reduction is Adriaensen (`arXiv:2601.12451`, Jan 2026). |
| **L7** | **Weak Strassen `mo-444412` Order-4 Disproof** | **`KNOWN` (Apr 2023)** | **Jin Xie (XIE JIN)**, MathOverflow 444412 (April 2023). |
| **L8** | **Gale–CS Conditioning Duality** $\sigma_{\min}(Q_{T^c}) = \sigma_{\min}(P_T)$ | **`KNOWN` (1977–2019)** | **Stewart (1977)**, **Paige–Saunders (1981)**, **Holmes–Paulsen (2004)**, **Cahill–Casazza (2019 `arXiv:1910.01733` Prop. 3.7 verbatim)**. Claim Lean 4 formalization only! |
| **L9** | **Moment-to-Threshold Integral Identity** $\sum T_x z_x^r = r(r-1)\int b^{r-2} H(b)\,db$ | **`KNOWN` (1913)** | **Peano's Kernel Theorem (1913)** ($n=1, f(z)=z^r$) / Breeden–Litzenberger (1978) / Carr–Madan (1998). |
| **L10** | **Continuous Odd-Part ReLU/SiLU Blindness** & **OMP Bound** | **`KNOWN` (2006–2019)** | **Bach (2017)**, **Basri et al. (2019)**, **Bietti–Mairal (2019)**, **Yang–Salman (2019)**; **Donoho–Elad–Temlyakov (2006)** / **Cai–Wang (2011 Thm 3.1)**. |
| **L11** | **Antisymmetric Order Binding $R_{\mathrm{ord}}$**, **Riccati ODE / Mode Starvation**, **Base IGA Penalty**, **Eckart–Young $1-r/d$** | **`KNOWN` (1936–2022)** | $R_{\mathrm{ord}} = 2 \times$ **Lévy area** (Lyons 1998; Chevyrev–Kormilitzin 2016); **Fukumizu (1998)** / **Saxe et al. (2014)** / **Braun et al. (2022)** / **Dai–Karzand–Srebro (2021)** / **Bansal et al. (2018)**; **Koyama–Yamaguchi (2020 IGA)** / **Pezeshki et al. (2021)**. |
| **L12** | **GHW-to-List-Decoding Framework & "Eliav–Roth" Citation** | **`OVERLAPS` (Jul 2026) + ERRATUM** | **Shengwei Liu & Chunyan Qin (`arXiv:2607.18941`, Jul 2026)**, **Jurrius–Pellikaan (2009–2013)**, SQS $S(3,4,2^m)$; drop non-existent `"Eliav–Roth"` (likely Ron M. Roth / Roth–Zémor). |
| **L13** | **Shannon/Hartley Supermodularity** & **Deterministic $d_\ell(A)$ Definition** | **`KNOWN` (1967–2014)** | **Fujishige (1978)**, **Krause–Guestrin (2005)**, **Linden–Mosonyi–Winter (2013)**; **Dunning–Robbins (1978)** UEP separation vector, **Hendrickx et al. (2014 IEEE TAC)** security index $\alpha_k$, **Barooah–Hespanha (2008)**. |
| **L14** | **Pure-Level OA LP Symmetry** & **Missing `KVSlimmer` Competitor** | **`OVERLAPS` (2016–2026)** | **Arquette–Bulutoglu (2016)**, **Bulutoglu–Ryan (2018)**, **Geyer–Bulutoglu–Rosenberg (`arXiv:1503.03910v3`, 2021)**; **Liu et al. (`KVSlimmer`, `arXiv:2603.00907`, Mar 2026)** missing from `PRIOR_ART_MATRIX.md`. |

---

## SECTION 5 — ACTIONABLE RELEASE BLUEPRINT ("HOW TO CLAIM WHAT WE MADE")

To lock in clean, unassailable scholarly priority with timestamps (GitHub `gnomon-public` v2 + arXiv / Zenodo DOIs + Lean 4 packages), package our verified Tier A + Tier B work into **six cleanly separated, zero-overclaim releases** — in exact order of readiness:

1. **Release 1 (Ready This Week — Zero Holds, Highest Clean Priority): *Single-Leaf Edge Reconstruction and Its First End-to-End Lean 4 Formalization***
   - **Contents:** `OrdinaryIsolatedMark.lean` (3,381 lines pure Lean 4.36.0 `[T1]`), `CONSECUTIVE_CLOSURE.md` (`[T2]`, patch L20 first!), `TIGHT_DIAGONAL_CLOSURE.md` (`[T2]`, patch L19 first!), `Closure.md`, and (after external review) `DIRECTED_ARM_CLOSURE.md`.
   - **Why first:** 100% immune to MEH (1987), complete Lean 4 proof verified `EXIT=0`, already passed two independent external referees on P1/P2.

2. **Release 2 (Ready This Week — Zero Holds, Pure Lean 4 Showcase): *Structural Partial Progress and Pure-`Init` Lean 4 Formalization of Althöfer's Two-Player `3n ± 1` Game***
   - **Contents:** All 15 pure-`Init` Lean 4.36.0 modules (`2026-12-13_althofer-2p-3n1`, `27,858` certs: Grand Trichotomy, `60.61%` cover, `29.90%` forced descent, Global Escalator Reduction, `AlthoferTerras` $M^* = 24$) + companion Stochastic Collatz Prize 0 finite hitting floors (`80.07%` / `31.94%`).
   - **Bonus upgrade (1–2 days):** Add the adaptive variable-depth cover (`m = 12..28`) to make it a **machine-checked Density-1 theorem**!

3. **Release 3 (Ready This Week — Flagship Applied / Theory Paper): *Stable Dilworth Conditioning, Saturated-Core Target Erasure Distance, and Fault-Tolerant Bipolar EEG Montage Synthesis***
   - **Contents:** Stable Dilworth Budget $N_s^{(p)}$ (`30 → 35 → 40`), Saturated-Core $q_*(b; \ell)$ + Obstruction A.1 + $t^{-2}\log t$ helper law, algebraic–stochastic collapse $d_\ell(A_b) \stackrel{\text{a.s.}}{=} q_*(b; \ell) = \lambda_G(a, b)$, exact ternary minimax `172/243` (after adding 1-trimmed midrange comparison), Regime-2 cross-channel cancellation dichotomy (`Thms 7–10`), `Superposition.lean` + `Price.lean` + `Budget.lean` + `Recovery.lean` (axiom-free!), and real PhysioNet `EEGMMIDB` (`120/120` vs `28/120`, scaled to `S011–S109` for journal submission).
   - **Critical hygiene:** Cite Pitman / Kagan–Linnik–Rao for `N.3–N.5` (strip `PRIOR_ART_MATRIX.md` L17 overclaim!), Cahill–Casazza Prop. 3.7 for Gale–CS, Dunning–Robbins / Hendrickx for $d_\ell(A)$, and Fujishige / Lovász / Schrijver for $S_*$ and classical Dilworth!

4. **Release 4 (Short Referee Pass → Release): *Stanley's Switching Reconstruction ($4 \mid n$): Masked-Deletion Algebra in Lean 4, Support Doubling, and Two-Graph Group Obstructions***
   - **Contents:** `Deck.lean`, `opg-switching-reconstruction-conjecture.R3.H2.R1.lean`, `SwitchingMasks.lean` (28 Lean theorems), plus refereed `Switching-Bound.txt` (`|U| \ge 2^{k+1}`, span $\ge k+3$) and primitive ($n \ge 92$) / pair-primitive ($n \ge 76$) / wreath ($b \ge 95$) closures — citing Stanley (1985), Ellingham (1996), and Niesink (2010).

5. **Release 5 (Referee Drafts `#24–#25` + Reframe Regime 1 → Release): *Real-Linear Deletion Kernels, Zero-Floor Box 2A, and Single-Orbit Rigidity for Edge Reconstruction***
   - **Contents:** `BlocksCriterion.lean` + `BlocksOrbitRigidity.lean` (8,401 lines pure Lean 4.36.0) + `Threshold.md` + `Trees.md`/`TwoPaths.md` + Box 2A Zero-Floor (`#6–#10, #20–#21`, refereed `#25` $N=6,328$ falsifier) + real-kernel `(SPS)` lifting to Box 1 connected bidegreed cores (refereed `#24`, strictly outside MEH 1987) + `Rank.md` / `Challenge.md` / `> 18a/11` — explicitly framing Regime 1 as a `Sym(V)`-free real-kernel alternative proof of MEH (1987)!

6. **Release 6 (After `TwoSigns.md` Hostile Audit & Hertner Diff → Release): *Coding Theory & Finite Geometry Bundle***
   - **Part A (Ready Now):** $\mathbb{F}_{97}$ `Five.lean` + 1-line reduction + `126.53 → 121` $K_5$–$K_7$ clique cover + KoalaBear `Theorem A1` / `IntegerIncidence.lean` / `FilteredMinors.lean` / `Box₅`–`Box₈` / `70.42–70.78` (explicitly positioned alongside Hertner `hexagon:2612.02408v1`).
   - **Part B (Gated on Hostile Audit of `TwoSigns.md`):** If `TwoSigns.md`'s odd-characteristic plane minimum-distance lower bound $d \ge 2q - h$ survives a hostile line-by-line referee audit, elevate it immediately to a **standalone top-priority finite-geometry paper** alongside `arxiv-2601.12451.R2.lean`!
