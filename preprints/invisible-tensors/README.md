# Invisible tensors and graph symmetries

LocalSymmetry / Gnomon · 16 December 2026 · Research preprint, version 1.0

**Which signed discrepancies can a family of observations miss?** The first answer is linear. Suppose that testing one side costs $i$ and testing the other costs $j$. Let $U_i$ and $V_j$ be the one-sided spaces invisible to all tests of strictly lower cost, and let $d$ denote minimum nonzero support. With a budget strictly below $t$, the invisible matrices satisfy

$$
\mathcal K_t=\sum_{i+j=t} U_i\otimes V_j,\qquad
d(\mathcal K_t)=\min_{i+j=t}d(U_i)d(V_j).
$$

The indices are nonnegative and $d(0)=\infty$. The second equality holds on the full rectangle. With forbidden cells, a weighted inequality survives.

The second question is whether two actual objects could produce such a discrepancy. In edge reconstruction, a fixed exterior requires the positive placements to form one orbit and the negative placements to form another. On the disjoint union of paths on four and eight vertices there is an **11-dimensional** space of signed solutions, yet no solution with one orbit of each sign under a vertex permutation group. [TwoPaths.md](TwoPaths.md) gives the argument.

**Scope.** Lean checks the filtered linear theorem, weighted bound, terminal characterization and rank-one rigidity. The symmetry and graph arguments are written proofs under review with finite checks and stated literature dependencies. They give necessary conditions on hypothetical rivals in the edge reconstruction conjecture (ERC). The unrestricted conjecture remains open in this work. No priority claim is made.

## Reading order

| Topic | Where to start |
|---|---|
| Linear observations | [Theory.md](Theory.md) gives the argument, including a cycle test for gluing local lines. [Formal.md](Formal.md) identifies the precise Lean statements in [Filtered.lean](Filtered.lean). |
| Equality and symmetry | [Symmetry.md](Symmetry.md) studies the sign characters of minimum discrepancies. |
| Small signed set systems | [Transitive.md](Transitive.md) treats transitive positions using a published classification of trades. [Factor.md](Factor.md) removes that transitivity assumption and bounds the residual number of coupled choices by four below twice the minimum. |
| Graphical support | [Graphs.md](Graphs.md) doubles the support lower bound for the specified two-orbit systems with a common histogram and no isolates. [Small.md](Small.md) computes the positive-degree cases on four through six edges. |
| Tree kernels | [Trees.md](Trees.md) identifies the parity line on the four-vertex path as the only exception among single nontrivial tree types. [TwoPaths.md](TwoPaths.md) treats two nontrivial paths. |
| Return to ordinary edge decks | [Transfer.md](Transfer.md) proves the threshold restriction, gives the quartet symmetry test and states where movable isolates obstruct the reduction. |

## Reproduction

From this directory with Elan and Git, run the following. The toolchain is Lean 4.33.0 and the Lake configuration pins the Mathlib revision.

~~~sh
lake update
lake exe cache get
lake env lean Filtered.lean
~~~

[Filtered.log](Filtered.log) records the compiler version, seven axiom reports and the SHA-256 of the source. All seven list only propext, Classical.choice and Quot.sound. To reproduce the finite controls, use Python with assertions enabled, NetworkX and NumPy. The reference environment used Python 3.14.3, NetworkX 3.6.1 and NumPy 2.4.6.

~~~sh
python -B controls.py
python -B blocks.py
python -B small.py
python -B spider.py
python -B trees.py
python -B sixpath.py
python -B pathchecks.py
~~~

Compare stdout with the corresponding log. [controls.log](controls.log) records the small examples, [blocks.log](blocks.log) the symmetry blocks, [small.log](small.log) the smaller direct ranks and [spider.log](spider.log) the spider relation. [trees.log](trees.log) covers 5,432 nonpath trees on 5–14 vertices. [sixpath.log](sixpath.log) and [pathchecks.log](pathchecks.log) record the path tests. The written proofs explain how the finite ranks enter the deductions.

For citation, include the commit used and [CITATION.cff](CITATION.cff).
