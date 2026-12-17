# Alternating tensor columns and the cost of excluding odd graph symmetries

**Working draft under review · LocalSymmetry / Gnomon · 16 December 2026**

[Proof and hypotheses](Proof.md) · [Lean source](Propagation.lean) · [Finite checks](controls.cjs) · [Expected output](controls.log) · [Citation](CITATION.cff)

## What can be reused

For a silent word array, the pairs of positions that are never blank together determine the maximal alternating columns. For the equivalence with antisymmetry assume that only zero has double zero. The forward implication also works in characteristic two. Section 1 gives the smaller signed incidence system on the column orbits.

| Lean namespace | Entry points | Input to supply |
|---|---|---|
| `Gnomon.Words` | `alternating_iff`, `columns`, `distinct`, `unique_neighbor` | All erasure sums, with forbidden words extended by zero. Check the doubling hypothesis where required. |
| `Gnomon.Propagation` | `glue`, `pair_repair`, `repair_theorem` | Actual supported three-cycles. A projected action on a patch is insufficient. For exact equality, exclude a transposition. |
| `Gnomon.Lifts` | `small_kernel`, `simultaneous`, `alternating_kernel` | A simple quotient. Simultaneous restrictions require normality, individual surjectivity and noncommutativity. |
| `Gnomon.Anchor` | `relocate`, `binary_lift`, `graph_lift` | Equivariant blocks, the move and correction hypotheses in `Data`, and witnesses for the prescribed pair images. |

## Claims still under review

[Sections 3–6](Proof.md) give a written argument for overlapping supports. For a finite unary and binary relational structure whose full automorphism group induces **exactly** $A_n$ on a distinguished sort of $n\ge13$ labels, the proposed bound forces an orbit outside that sort of size at least $2\binom{n}{4}$. The kernel on the labels may be nontrivial. The draft also treats fixed arity asymptotically.

Applied to the [earlier matching-case reduction](../movable-isolates/Thirteen.md), this would force at least 1,430 additional vertices in one orbit and at least 1,486 vertices in total after removing common isolates. The graph-specific reduction and the orbit bound are written proof candidates. The independent case and the edge reconstruction conjecture remain open here. Keep downstream claims conditional on these inputs.

## Replay and import

The sibling [Lean project](../invisible-tensors/lakefile.toml) pins Lean 4.33.0 and mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d`. From the repository root, initialize that environment if needed, then check the file.

```sh
cd preprints/invisible-tensors
lake update
lake exe cache get
lake env lean ../alternating-columns/Propagation.lean
```

The file prints axioms for 15 declarations. The expected set is `propext`, `Classical.choice` and `Quot.sound`. To use the declarations in a different project with the same dependencies, copy `Propagation.lean` into its Lean source root, build it as a module, then use `import Propagation`. No extra local modules are required.

Run the following from this draft directory using Node.js. No npm install is needed.

```sh
node controls.cjs
```

Compare the three JSON lines with [controls.log](controls.log). The checks include all 142,884 ordered pairs of supports of size at most three on thirteen labels, 1,512 modular row-space comparisons and 8,981 signed basis vectors. The code checks finite cases and label bookkeeping. It does not enumerate all graph actions or certify the general orbit bound.

For further review, first audit the transition between anchor sets in Section 3 and the two-support correction in Section 4. For reconstruction, the next question is whether the deletion equations inside the required large orbit force an odd lift.
