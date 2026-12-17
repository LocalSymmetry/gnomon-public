# Movable isolates and an alternating action on thirteen labels

**Working draft · 16 December 2026 · LocalSymmetry / Gnomon**

The graph arguments are proof candidates under review. The formalization covers two algebraic lemmas. The edge reconstruction conjecture remains open in this work. No priority is asserted.

## The question

Suppose two nonisomorphic simple graphs have the same multiset of spanning one-edge deletions. Remove common isolates and let $d$ be the minimum degree. Consider the graph $J$ induced by the vertices of degree $d$ or $d+1$. An isolated vertex of $J$ can have many neighbors outside $J$, and its label may become an internal leaf in another completion. Discarding its label would lose terms from the deletion equations.

**First reduction.** If $J$ has only one nontrivial component and that component is a tree with at least four edges, the tree must be a star or a four-vertex path with the same positive number of extra leaves at each vertex. The proof freezes the leaf assignments before applying the [single-tree theorem](../invisible-tensors/Trees.md).

## When thirteen labels appear

The following result has additional hypotheses. Take $d=3$, the path case with one additional leaf per vertex, and exactly one isolated vertex of $J$ of full degree three. Other isolated vertices of $J$ of full degree four are allowed. Write $R$ for the four path vertices and $F$ for the four leaves together with that one degree-three isolate. Put $O=V\setminus(R\cup F)$.

* The graph on $O$ has minimum degree at least four. Each of its vertices touches at most one member of $R\cup F$.
* Consider the vertices of degree four **inside the graph on $O$**. If any two are adjacent, their induced graph consists of exactly four disjoint edges and any number of isolates.
* In this matching case the eight ends of those edges join the five labels of $F$ to form a distinguished set $U$ of size thirteen. Forget the contacts at $R$ and the four matching edges. The group induced on $U$ by automorphisms preserving $U$, its remaining incidences and the graph on $W=O\setminus U$ is exactly $A_{13}$.
* The thirteen neighborhoods in $W$ are disjoint triples. A separate extension lemma for colored graphs forces at least thirteen additional vertices in $W$. Hence this branch requires at least **69 vertices** after deleting common isolates.

The order bound only concerns this branch. The structural test is that all even permutations of the thirteen labels must extend through the remaining graph, and no odd permutation can extend. The proof does not exclude the independent case, construct a compatible exterior, or treat arbitrary threshold graphs.

## Proof sequence

| File | Purpose |
|---|---|
| [Reduction.md](Reduction.md) | Threshold closure, the two tree shapes, the minimum-support calculation and the exact action on five saturated roles |
| [Exterior.md](Exterior.md) | Lifting from a blank label to all words, degree crossings and the six occupied roles in the minimum-degree-three case |
| [Thirteen.md](Thirteen.md) | Analyzing a single remaining edge, forcing a matching, and generating the exterior alternating action |
| [Triples.md](Triples.md) | Independent group lemma showing that a colored graph on triples admitting every even block permutation also admits every odd one |

## Checks and dependencies

The earlier [Invisible tensors and graph symmetries](../invisible-tensors/) supplies the ordinary-deck reduction, the minimum-neighbor bound and the single-tree theorem. That theorem uses a published irreplaceability result and two finite rank calculations. Those dependencies carry through to this draft.

[BlankLift.lean](BlankLift.lean) contains the blank restriction and the lift of a finite sum of erasure equations. The local proof was accepted by Lean 4.33.0 with only propext, Classical.choice and Quot.sound. The source here is a transcription of that checked version. Replay it from the companion directory using its pinned toolchain and Mathlib revision.

~~~sh
cd preprints/invisible-tensors
lake update
lake exe cache get
lake env lean ../movable-isolates/BlankLift.lean
~~~

[verify.mjs](verify.mjs) is a dependency-free collection of finite controls. Run it from this directory with Node.

~~~sh
node verify.mjs
~~~

Compare with [verify.log](verify.log). It checks the signed graph rows on 1,440 interiors, the local boundary possibilities in the four-edge matching argument, the 81 representative choices of alternative repairs, and the cyclic shift calculation in the group lemma. The triple-orbit test uses a representative pair flip accompanied by an odd permutation of the five labels. Any such companion can be adjusted to the indicated transposition by the even five-label group. The controls are finite consistency checks, with the general arguments given in the notes.

For citation include [CITATION.cff](CITATION.cff) and the Git revision.
