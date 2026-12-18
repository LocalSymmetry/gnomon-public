# Cubic configurations over $\mathbb{F}_{97}$, KoalaBear proximity-gap lemmas, cylinder reductions, and a GCT-199 refutation

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

[Exact max 5 cubics (Lean 4)](lean/Five.lean) · [$\mathbb{F}_{97}$ cubic cycle bounds](F97-Cubic-Cycles.md) · [Scalar transfer](Scalar.md) · [KoalaBear Wave-7 summary](KoalaBear-Wave7-Summary.md) · [Cylinder reduction R2 (Lean 4)](lean/arxiv-2601.12451.R2.lean) · [Refutation of L-gct-199](PROOF_OF_NOT_L_GCT_199.md) · [Citation](CITATION.cff)

This preprint bundles four machine-checked algebraic and coding-theory contributions developed in Lean 4 (`v4.36.0` pure `Init`/`Std` and `v4.33.0` + Mathlib), together with exact rational/JSON certificates and explicitly delineated open boundaries.

## Contents and verification status

| Topic | Files | Status | What is proved |
|---|---|---|---|
| Exact cubic lists over $\mathbb{F}_{97}$ & cycle bounds | [lean/Five.lean](lean/Five.lean), [lean/Count.lean](lean/Count.lean), [Scalar.md](Scalar.md), [F97-Cubic-Cycles.md](F97-Cubic-Cycles.md), [certificate_R_534_worst_w.json](certificate_R_534_worst_w.json), [certificate_R_13334_champ54.json](certificate_R_13334_champ54.json), [verify_f97_claims.py](verify_f97_claims.py) | **Lean 4.36.0 Std** (`checkFive` **axiom-free**, `EXIT=0`) + exact LP/B&B certificates | Exact maximum of 5 cubics agreeing on $t = 12$ of 32 points over $\mathbb{F}_{97}$; structural reduction $L \ge 1{,}469 \Rightarrow N_f \le 105$, $K_5$–$K_7$ clique-cover bound `121`, and explicit 20-triple uniform mixture proving every edge-marginal / pair-cycle LP is pinned $\ge 126.53$. |
| KoalaBear standalone lemmas & `Theorem A1` | [lean/IntegerIncidence.lean](lean/IntegerIncidence.lean), [lean/FilteredMinors.lean](lean/FilteredMinors.lean), [lean/Koala7078_Bridge511To4099Cert.lean](lean/Koala7078_Bridge511To4099Cert.lean), [KoalaBear-Wave7-Summary.md](KoalaBear-Wave7-Summary.md) | **Lean 4.36.0 pure `Init`** (`EXIT=0`) + written synthesis | Pure-kernel integer incidence, filtered rank-minor stratification, and `Box₅` bridge ($h \in [511, 4099]$); polynomial transport $3 \deg X \le D \deg S$ closing liftable and non-integrable $\mathbb{P}^4_F$ surfaces while identifying exact integrable non-liftable obstructions `K1`/`K2`. |
| Adriaensen Cylinder Conjecture 1.10 reduction | [lean/arxiv-2601.12451.R2.lean](lean/arxiv-2601.12451.R2.lean), [lean/Counts.lean](lean/Counts.lean), [lean/Pencil.lean](lean/Pencil.lean) | **Lean 4.33.0 + Mathlib** (Std 3 axioms) | Formal 564-line reduction of Adriaensen's Cylinder Conjecture (`arXiv:2601.12451`) to two subgoals `H1` and `H2`, plus verified pencil/ternary counting lemmas. *(See Scope below on held-out drafts.)* |
| Refutation of `L-gct-199` ($\dim_{\mathbb{C}} L \le 4$ sharp) | [PROOF_OF_NOT_L_GCT_199.md](PROOF_OF_NOT_L_GCT_199.md), [lean/LeanCerts_L_gct_199.lean](lean/LeanCerts_L_gct_199.lean), [lean/LeanCerts_L_gct_199_Extra.lean](lean/LeanCerts_L_gct_199_Extra.lean), [lean/Lgct199_Branch1Core.lean](lean/Lgct199_Branch1Core.lean), [certificates_not_L_gct_199.json](certificates_not_L_gct_199.json) | **Lean 4.36.0 pure `Init`** (`EXIT=0`) + **Lean 4.33.0 + Mathlib** (`Branch1Core`) + written 3-branch proof | Exact algebraic rank/Gram certificates and `no_lagrangian_invariant_of_full_alg_odd_trace` refuting `L-gct-199` ($\dim_{\mathbb{C}} L \le 4$ is sharp). |

## Reproduce

All seven standalone Lean `v4.36.0` modules in [lean/](lean/) require no Mathlib (see [lean/lean436_verify.log](lean/lean436_verify.log)):

~~~sh
cd lean
for f in Five.lean Count.lean IntegerIncidence.lean FilteredMinors.lean Koala7078_Bridge511To4099Cert.lean LeanCerts_L_gct_199.lean LeanCerts_L_gct_199_Extra.lean; do
  elan run leanprover/lean4:v4.36.0 lean "$f"
done
~~~

The Mathlib-dependent files (`arxiv-2601.12451.R2.lean`, `Counts.lean`, `Pencil.lean`, `Lgct199_Branch1Core.lean`) check against the pinned Lean `v4.33.0` + Mathlib environment in [invisible-tensors](../invisible-tensors/lakefile.toml).

## Scope and prior work

- **KoalaBear prior work:** We explicitly credit `better.codes` (`69.93` bits), Jeronimo (`arXiv:2609.05870`), BCPZZ (`arXiv:2609.08005`), and Hertner (`hexagon:2612.02408v1`, `70.14` bits conditional on Appendix A). We make no claim of being the first above 70 bits; our standalone modules and `Theorem A1` leave `OpenLemmaBPP` (integrable non-liftable `K1`/`K2` surfaces) open.
- **Companion distance preprint & non-claims:** The independently refereed lower-bound proof of $d(\mathcal{C}_1(2, q)^\perp) = 2q - h$ for all odd prime powers $q = p^e$ (where the upper bound is due to Lavrauw–Storme–Van de Voorde 2008/2010) and the Lean 4.33.0 proof of `OMA.solution : H1` now appear in the dedicated sibling preprint [odd-characteristic-plane-distance](../odd-characteristic-plane-distance/). We make no claim on Fubini poset Sperner (`mo-515645`, proved and Lean-formalized for all $n \ge 1$ by Jandhyala, `hexagon:2612.02557v1`) or on Weak Strassen `mo-444412.R1.H1` (whose priority belongs to Xie Jin).
