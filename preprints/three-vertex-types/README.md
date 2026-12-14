# Three vertex-deletion types for a tree

**LocalSymmetry / Gnomon · 13 December 2026 · AI-assisted preprint, v1.1**

[Read the proof candidate](Proof.md) · [Formal statement](Statement.lean) · [Exact ten-vertex theorem](Ten.lean) · [Lean replay](replay.log) · [Enumeration](Checks.md)

How little of a tree's vertex deck can we show someone and still identify the tree? Choose the vertices with the target in hand. Hand over only the unlabelled forests obtained by deleting them one at a time, including any isolated vertices. A rival tree has to produce each type at least once. **There are no multiplicities, marked vertices or shared labels.** The rival may have extra types.

**Proposed upper bound.** Every finite tree of order at least three has a choice of at most three such types that identifies it among trees, with one possible ordered exception. The balanced double star on six vertices has both its types present in the spider with arms of lengths 1, 1 and 3. Supplying the sum of squared degrees separates this pair, 22 versus 20.

**Status.** The universal upper bound has a [written proof under review](Proof.md). In Lean, `ThreeTypes.TreeTheorem` is the proposition to prove. The proofs of `energy_version` and `single_direction` take it as a hypothesis. A full formal proof still requires the graph arguments for recovering the rooted branches from centroid and leaf cards, including the equal halves joined along a path. The following results stand independently of that hypothesis.

| Lean result | What is proved |
|---|---|
| [Ten.exact_three](Ten.lean) and [Sharp.sharp](Sharp.lean) | Join two forks by an edge and attach two paths of length two to each fork. For this ten-vertex tree, the cards at vertices 3, 0 and 2 identify it. Every pair admits a nonisomorphic rival, even when choices can repeat. |
| [ThreeTypes.exception_real](Statement.lean) and [ThreeTypes.classify_double_star](Six.lean) | All six double-star deletions have explicit matches in the spider. Among all trees matching one leaf and one central card of the double star, these are the only two possibilities up to isomorphism. |
| [Reconstruction.leaf_completions](Leaf.lean) | Given any matching leaf card, every rival tree is obtained up to isomorphism by attaching one leaf somewhere on that card. |
| [Reconstruction.matched_moments and Reconstruction.two_leaves](Support.lean) | A leaf deletion and a deletion at a vertex missing the parent’s degree among its neighbours determine the entire degree distribution. In particular two leaf cards with different parent degrees suffice. |
| [Reconstruction.unique_parent and Reconstruction.separated_three](Support.lean) | The two cards identify the tree when the parent is the unique possible attachment of its degree. With one additional card, separation by residual degree at that card suffices. See the [proof and examples](Proof.md#8-when-two-cards-force-the-degree-distribution). |
| [Reconstruction.dominates](Support.lean) | With full one-sided inclusion and unequal sums of squared degrees, every vertex of the target must have a neighbour of the leaf parent’s degree. |
| [Reconstruction.radius_two](Radius.lean) | A centre card and a leaf card suffice under the local hypotheses in [Section 7](Proof.md#7-two-further-checks-independent-of-the-proposed-upper-bound), with no restriction on order. |
| [Centroid.first and Centroid.sizes](Centroid.lean), [Centroid.two_sizes and Centroid.wide](Trim.lean) | Cancellation and size constraints for matched trims of multisets of rooted types. These start from aligned multiset data. [Exchange.lean](Exchange.lean) supplies the underlying counting lemmas. |
| [Reconstruction.vertex_tree](VertexTree.lean) | Under full one-sided support inclusion and equal sums of squared degrees, the degree distributions agree and every matched deletion has the same neighbour-degree histogram. |

Every graph comparison in the formal statement uses a common finite vertex type. A permutation matches the two deleted vertices and preserves adjacency on survivors only. This expresses an arbitrary isomorphism of the cards, since any such map extends by pairing the omitted vertices. Three independent choices with repetitions encode a nonempty set of at most three types. The claim is about **tree rivals**. For background on the distinction from reconstruction with distinct deletions, see the [literature notes](Proof.md#the-statement).

## Reproduce the Lean results

From this directory with Lean's toolchain manager, Git and Python installed, run

```sh
lake update
lake exe cache get
lake env python -X utf8 replay.py
```

[replay.py](replay.py) compiles the eleven sources in a fresh temporary directory with Lean 4.33.0 and mathlib v4.33.0. The finite checks use kernel reduction. The script rejects proof placeholders, native decision procedures, compiler warnings and dependencies outside `propext`, `Classical.choice` and `Quot.sound` in the reported declarations. Expected final line is `PASS 11 modules 37 axiom reports`. The [recorded run](replay.log) includes SHA-256 digests of the UTF-8 sources normalized to LF. Parallel compilation can change the order of reports.

## Evidence and attribution

The [finite checks](Checks.md) cover all 1,346,022 unlabelled trees of orders 3 through 20. Only the stated ordered exception survived the selection rule. Separate tests cover equal rooted halves through order 26. Neither enumeration establishes the general bound.

Please cite **LocalSymmetry / Gnomon, *Three vertex-deletion types for a tree*, v1.1, 13 December 2026**, with the Git commit used. This record dates the statement, argument, Lean sources and computations together. It makes no claim of first discovery.
