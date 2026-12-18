# Real-linear edge-deletion kernels, block orbit rigidity, and Box 2A operator closure

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

[Block projector criterion (Lean 4)](lean/BlocksCriterion.lean) · [Orbit rigidity (Lean 4)](lean/BlocksOrbitRigidity.lean) · [Boundary transfer & cuts (Lean 4)](lean/Transfer.lean) · [Box 2A operator closure](papers/BOX2A_OPERATOR_CLOSURE.md) · [Short-path surgery `(SPS)`](papers/TWO_PATH_EXCHANGE_ERC.md) · [Tutte & card obstructions](papers/Rank.md) · [Citation](CITATION.cff)

This preprint gathers our Lean 4 formalizations for edge-deletion block projectors, orbit rigidity, and boundary transfer together with our refereed written theory of real-linear edge-deletion kernels ($\ker L \subset \mathbb{R}^{\mathcal{G}}$) in Box 2A and Regime 1.

## Important prior-art distinction (Myrvold–Ellingham–Hoffman 1987)

Standalone edge reconstructibility for connected $\{\delta, \delta+1\}$-bidegreed graphs — and more generally for every graph with $m \ge 4$ edges having no three consecutive degrees — was **already proved by Myrvold, Ellingham, and Hoffman (1987, *Journal of Graph Theory* 11:281–302)**. We make **no claim of novelty for standalone bidegreed ERC**. Our Regime 1 papers (`TWO_PATH_EXCHANGE_ERC.md`, `REGIME1_DISJOINT_BRIDGES_AND_CDIST_ERC.md`, `REGIME1_COMPLETE_BIDEGREED_CLOSURE_ERC.md`) are included specifically as an **independent `Sym(V)`-free real-linear kernel engine** (`(SPS)` short-path interior surgery + Exchange-System Growth) that proves $f = 0$ directly over $\mathbb{R}$ without vertex-symmetry group reductions, designed to lift onto ambient graphs with three or more consecutive degrees.

## Headline contributions and verification status

| Component | Files | Status | What is proved |
|---|---|---|---|
| Block projector criterion & orbit rigidity | [lean/BlocksCriterion.lean](lean/BlocksCriterion.lean) (`3,450` L) · [lean/BlocksOrbitRigidity.lean](lean/BlocksOrbitRigidity.lean) (`4,951` L) | **Lean 4.36.0 pure `Init`** (`EXIT=0`, [lean/lean436_verify.log](lean/lean436_verify.log)) | Exact block coloring criterion over $\mathbb{R}$ and $\mathbb{Z}$ (`even_block_blocks_distinct_colorings`, `odd_block_always_exists`) and exact even-width orbit rigidity (`no_C2_quotient_of_Sk`, `even_width_orbit_exact_rigidity`). |
| Boundary transfer, cut certificates, coupled operators & deck recovery | [lean/Transfer.lean](lean/Transfer.lean), [lean/Cuts.lean](lean/Cuts.lean), [lean/Coupled.lean](lean/Coupled.lean), [lean/Orbit.lean](lean/Orbit.lean), [lean/Conditional.lean](lean/Conditional.lean), [lean/MarkedCard.lean](lean/MarkedCard.lean) | **Lean 4.36.0 Std** (`EXIT=0`) + **Lean 4.33.0 + Mathlib** (`MarkedCard.log`) | Boundary measurement factorization, 15 width-4/5/6 cut certificates, coupled ladder/binary-bag invariants, polarization & conditional deck recovery, marked-card site forcing. |
| Box 2A Zero-Floor & Operator Closure | [papers/STAR_FIBER_ERC.md](papers/STAR_FIBER_ERC.md), [papers/BOX2A_OPERATOR_CLOSURE.md](papers/BOX2A_OPERATOR_CLOSURE.md), [papers/ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md](papers/ZERO_FLOOR_AND_D1_MULTIGRAPH_ERC.md), [papers/OVERLAPPING_FACE_ANNIHILATION_ERC.md](papers/OVERLAPPING_FACE_ANNIHILATION_ERC.md), [papers/INTRINSIC_BOUNDARY_SITE_ROW_ERC.md](papers/INTRINSIC_BOUNDARY_SITE_ROW_ERC.md), [papers/TWO_ORBIT_CORE_RIGIDITY_ERC.md](papers/TWO_ORBIT_CORE_RIGIDITY_ERC.md), [papers/AFFINE_SLICE_PURE_BOX2A_ERC.md](papers/AFFINE_SLICE_PURE_BOX2A_ERC.md) | **Independently refereed paper proofs** | Boolean Hard Lefschetz on star fibers, Zero-Floor star-forest theorem, 100% No-Pure, `(OFA)`, `(MU)`, orbit-load contiguity, $d=1$ multigraph & dominated Box 2A, all-$d$ polar-tensor bounds ($N \le 2r + 1$), and large-$N$ linear-kernel falsifiers ($N = 8, 10, 17$). |
| Real-linear `(SPS)` & Exchange-System Growth engine | [papers/MINPATH_PARITY_ERC.md](papers/MINPATH_PARITY_ERC.md), [papers/GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md](papers/GLOBAL_CONTRACTION_AND_GENERAL_WALLS_ERC.md), [papers/TWO_PATH_EXCHANGE_ERC.md](papers/TWO_PATH_EXCHANGE_ERC.md), [papers/REGIME1_DISJOINT_BRIDGES_AND_CDIST_ERC.md](papers/REGIME1_DISJOINT_BRIDGES_AND_CDIST_ERC.md), [papers/REGIME1_COMPLETE_BIDEGREED_CLOSURE_ERC.md](papers/REGIME1_COMPLETE_BIDEGREED_CLOSURE_ERC.md), [papers/PARTIAL_PURE_AND_BIDEGREED_ERC.md](papers/PARTIAL_PURE_AND_BIDEGREED_ERC.md) | **Independently refereed paper proofs** | `Sym(V)`-free real-linear kernel closure for all odd $\rho \ge 5$ (`(SPS)`) and all Regime 1 bidegreed fibers (independent of MEH 1987's combinatorial proof). |
| Box 1 signed high cores, tight closure & support-implication modules | [papers/BOX1_SIGNED_CORES_AND_SUPPORT_IMPLICATIONS_ERC.md](papers/BOX1_SIGNED_CORES_AND_SUPPORT_IMPLICATIONS_ERC.md) | **Independently refereed paper proof** | Exact Box 1 transfer audit, `(SK3-SINGLE) => f == 0`, **unconditional ERC for all connected $\{r, r+1\}$-bidegreed Box 1 high cores** (ambient graphs with $\ge 3$ consecutive degrees, strictly outside MEH 1987!), tight closure $q = \delta + 1$, and exact single/multi-block support-implication module classification. |
| Common-joint-bidegree falsifiers & small-orbit rigidity | [papers/COMMON_FDS_FALSIFIER_AND_SMALL_ORBIT_ERC.md](papers/COMMON_FDS_FALSIFIER_AND_SMALL_ORBIT_ERC.md) | **Independently refereed paper proof** | Repaired $S_N$-invariant `(SYS)` falsifiers (`N = 6,328` at $r=2$ and `N = 17,204` at $r=3$) carrying a common joint $(x, y)$-bidegree multiset, plus single-step-run vanishing and two-orbit collapse. |
| Sharp thresholds & explicit obstructions | [papers/Threshold.md](papers/Threshold.md), [papers/Rank.md](papers/Rank.md), [papers/Challenge.md](papers/Challenge.md) | **Written proofs** | Unordered one-hub threshold $k \ge r + b - 2$; Tutte decorated Catalan row-cap obstruction at $D = 3$; infinite Petersen-chain tripod family ($12 + 60t$ vertices) showing selected + mixed cards do not suffice for ERC. |

## Reproduce

All seven standalone Lean `v4.36.0` modules in [lean/](lean/) require no Mathlib:

~~~sh
cd lean
for f in Transfer.lean Cuts.lean Coupled.lean Orbit.lean Conditional.lean BlocksCriterion.lean BlocksOrbitRigidity.lean; do
  elan run leanprover/lean4:v4.36.0 lean "$f"
done
~~~

`MarkedCard.lean` uses the pinned Mathlib checkout in [invisible-tensors](../invisible-tensors/lakefile.toml) (`lake env lean ../erc-real-kernels-and-box2a/lean/MarkedCard.lean`). See [lean/lean436_verify.log](lean/lean436_verify.log) and [lean/MarkedCard.log](lean/MarkedCard.log).

## Scope

- All Box 2A and Regime 1 graph-theoretic papers in [papers/](papers/) are written, refereed paper proofs; none of those graph-level arguments are yet formalized in Lean 4.
- Unrefereed working drafts extending `(SPS)` to multigraphs and masked kernels remain held out of this release pending independent refereeing.
- The general Edge Reconstruction Conjecture remains open.
