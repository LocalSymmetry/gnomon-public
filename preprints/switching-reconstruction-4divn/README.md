# Switching reconstruction when $4 \mid n$: Lean Walsh–Hadamard kernels, mask geometry, and automorphism bounds

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

[Stanley $4 \nmid n$ in Lean 4](Deck.lean) · [Switching-mask theorems in Lean 4](SwitchingMasks.lean) · [Formal reduction R3.H2.R1 in Lean 4](opg-switching-reconstruction-conjecture.R3.H2.R1.lean) · [Support & span bounds](Main.md) · [Wreath analysis](WREATH_ANALYSIS.md) · [Primitive groups](Switching.md) · [Citation](CITATION.cff)

Stanley (1985) proved that every graph on $n$ vertices with $4 \nmid n$ is reconstructible from its Seidel switching deck; the switching reconstruction conjecture remains open for $4 \mid n$ (with computational verification through $n = 8$ and $n = 12$ established by Niesink 2010; see Ellingham 1996 for background).

This preprint collects three Lean 4 + Mathlib formalizations for the switching deck kernel (`Deck.lean`, `opg-switching-reconstruction-conjecture.R3.H2.R1.lean`, and `SwitchingMasks.lean`) together with written structural lower bounds for the remaining $4 \mid n$ case: exponential support and linear span lower bounds on switching-deck kernel elements, and automorphism-group order bounds for primitive, pair-primitive, and imprimitive wreath actions.

## Contents and verification status

| Component | Files | Status | What is proved |
|---|---|---|---|
| Walsh–Hadamard deck kernel & Stanley $4 \nmid n$ | [Deck.lean](Deck.lean) · [Deck.log](Deck.log) | **Lean 4.33.0 + Mathlib** (56 decls, Std 3 axioms) | Layer eigenvalues, exact layer inversion, middle-layer collision forcing $4 \mid n$, Stanley's $4 \nmid n$ reconstruction theorem, kernel support & imbalance invariants. |
| Switching-deck reduction `R3.H2.R1` | [opg-switching-reconstruction-conjecture.R3.H2.R1.lean](opg-switching-reconstruction-conjecture.R3.H2.R1.lean) · [stage-4331.log](stage-4331.log) | **Lean 4.33.0 & 4.33.1 + Mathlib** (Std 3 axioms) | Formal reduction `main : H1 → H2 → R3.H2` of the switching-reconstruction subproblem to `H1` ([H1.md](H1.md)) and `H2`. |
| Graded hypercube commutators & mask kernels | [SwitchingMasks.lean](SwitchingMasks.lean) · [SwitchingMasks.log](SwitchingMasks.log) | **Lean 4.33.0 + Mathlib** (28 main theorems, Std 3 axioms) | Graded hypercube commutators, `mask_gain_normSq`, `odd_block_kills_mask_kernel`, `support_card_ge_two_pow` ($|U| \ge 2^{k+1}$), block-occupancy stepping, and two-block balancing. |
| Exponential support & linear span bounds | [Main.md](Main.md), [Span.md](Span.md), [Linear.md](Linear.md), [Masks.md](Masks.md), [H1.md](H1.md) | **Written working drafts** | Kernel support $|U| \ge 2^{k+1}$, linear span $\ge k + 3$, and invariant-matrix proof of `H1`. |
| Automorphism & wreath bounds ($4 \mid n$) | [Switching.md](Switching.md), [Pairs.md](Pairs.md), [Blocks.md](Blocks.md), [WREATH_ANALYSIS.md](WREATH_ANALYSIS.md), [wreath_audit.py](wreath_audit.py) | **Written working drafts + finite checks** | Lower bounds for non-reconstructible $4 \mid n$ pairs: primitive automorphism groups $n \ge 92$, pair-primitive $n \ge 76$, and imprimitive wreath $S_2 \wr S_b$ with $b \ge 95$ (plus finite check [wreath_audit.log](wreath_audit.log)). |

## Reproduce

All three `.lean` files use Lean `v4.33.0` (or `v4.33.1`) with the pinned Mathlib checkout in the sibling [invisible-tensors](../invisible-tensors/lakefile.toml) Lake project:

~~~sh
cd preprints/invisible-tensors
lake update
lake exe cache get
lake env lean ../switching-reconstruction-4divn/Deck.lean
lake env lean ../switching-reconstruction-4divn/SwitchingMasks.lean
lake env lean ../switching-reconstruction-4divn/opg-switching-reconstruction-conjecture.R3.H2.R1.lean
~~~

For the finite imprimitive wreath audit (Python 3.10+ standard library):

~~~sh
python wreath_audit.py
~~~

## Scope and prior work

- **Prior work explicitly credited:** Stanley (1985) settled switching reconstruction for $4 \nmid n$; Ellingham (1996) surveyed switching reconstruction; Niesink (2010, University of Ottawa M.Sc. thesis) verified switching reconstruction computationally for $n = 8$ and $n = 12$. We make no priority claim on $n = 8$ or $n = 12$ computational checks.
- **What remains open:** The general switching reconstruction conjecture for $4 \mid n$ remains open. In the formal reduction `R3.H2.R1`, child `H1` has a written proof (`H1.md` / `Span.md`) not yet formalized in Lean, and child `H2` remains open. Wreath Theorems 2–4 in `WREATH_ANALYSIS.md` and the group-order bounds in `Switching.md` / `Pairs.md` / `Blocks.md` are written proofs outside Lean.
