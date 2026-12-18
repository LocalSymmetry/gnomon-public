# Edge reconstruction for graphs with a single leaf

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

[Isolated ordinary marks (Lean 4)](OrdinaryIsolatedMark.lean) · [Consecutive-degree closure](CONSECUTIVE_CLOSURE.md) · [Tight-diagonal closure](TIGHT_DIAGONAL_CLOSURE.md) · [Low tuple (5,4,1,1) closure](LOW_TUPLE_5411_CLOSURE.md) · [Bivalent closure](Closure.md) · [Bipartite counterexample](Bipartite.md) · [Citation](CITATION.cff)

Attach a single leaf $x$ to a core graph $C$ of minimum degree at least two. The single edge-deletion card with an isolated vertex immediately recovers the unlabelled core $C$ up to isomorphism; the entire edge-reconstruction problem reduces to locating the attachment mark $v \in V(C)$ inside $C$.

This preprint collects a complete, self-contained **pure Lean 4** graph-theoretic proof for isolated ordinary marks (`OrdinaryIsolatedMark.lean`, 3,381 lines, zero Mathlib, zero `sorry`, standard axioms only), together with written, independently refereed closures across the consecutive endpoint-degree strip $Q = A - 1$ (`CONSECUTIVE_CLOSURE.md`, `TIGHT_DIAGONAL_CLOSURE.md`), the earlier bivalent-mark notes (`Shadow.md`, `Gap.md`, `Isolated.md`, `Arms.md`, `Paired.md`, `Closure.md`), and the infinite $4n + 13$ bipartite counterexample showing that shadow plus two-leaf cards alone cannot settle single-leaf reconstruction (`Bipartite.md`).

## Contents and verification status

| Component | File | Status | What is proved |
|---|---|---|---|
| Isolated ordinary marks | [OrdinaryIsolatedMark.lean](OrdinaryIsolatedMark.lean) · [Ordinary.md](Ordinary.md) | **Lean 4.36.0 pure `Init`** (`EXIT=0`, [ordinary_lean.log](ordinary_lean.log)) | Complete end-to-end graph theorem: if a single leaf is attached at a vertex $v$ of core degree $r \ge 3$ whose core neighbors are all bivalent, the ordinary spanning edge deck determines $G$ up to isomorphism (plus concrete instance `k23Leaf_edge_reconstructible`). |
| Consecutive strip $Q = A - 1$ | [CONSECUTIVE_CLOSURE.md](CONSECUTIVE_CLOSURE.md) · [ConsecutiveClosureAudit.lean](ConsecutiveClosureAudit.lean) | **Refereed paper + Lean audit** ([lean_audit.log](lean_audit.log)) | Closes $A \ge 5$, $Q = A - 1$, $|N_C(p) \cap B| \ge 3$, $d_H(p) \notin \{d_H(q), d_H(q) + 1\}$ with no independence or degree-gap assumption. Lean verifies the histogram, pigeonhole, and parameter-classification steps; graph Steps 1–5 are written proofs. |
| Tight diagonal $d_H(p) = d_H(q)$ | [TIGHT_DIAGONAL_CLOSURE.md](TIGHT_DIAGONAL_CLOSURE.md) | **Refereed paper** | Closes the tight diagonal whenever $p, q$ differ in triangle count $t_H(\cdot)$ or in rooted copies $c_F(H, \cdot)$ of any graph $F$ with $\delta(F) \ge 3$. |
| Low diagonal tuple $(5, 4, 1, 1)$ | [LOW_TUPLE_5411_CLOSURE.md](LOW_TUPLE_5411_CLOSURE.md) | **Refereed paper** | Closes $(A, Q, d_H(p), d_H(q)) = (5, 4, 1, 1)$ unconditionally via flip-free lower-center ($q$-side) exterior dynamics and cycle-arm capacity ($4c$ vs $4c - 2$), requiring no rooted $H$-invariant. |
| Earlier bivalent criteria | [Shadow.md](Shadow.md), [Gap.md](Gap.md), [Isolated.md](Isolated.md), [Arms.md](Arms.md), [Paired.md](Paired.md), [Closure.md](Closure.md) | **Written working notes** | Setup, gap/independence criteria, and the $Q \ne A - 1$ bivalent closure extended into the consecutive strip above. |
| Shadow + two-leaf obstruction | [Bipartite.md](Bipartite.md) · [bipartite.py](bipartite.py) | **Written proof + finite check** | Infinite family of nonisomorphic single-leaf bipartite graphs ($N = 4n + 13$) with identical shadow and two-leaf cards, split by the full ordinary deck. |

## Reproduce

The Lean proofs depend only on core Lean 4 (`v4.36.0`, pure `Init`, no Mathlib required):

~~~sh
elan run leanprover/lean4:v4.36.0 lean OrdinaryIsolatedMark.lean
elan run leanprover/lean4:v4.36.0 lean ConsecutiveClosureAudit.lean
~~~

The Python scripts use Python 3.10+ standard library only:

~~~sh
python ordinary_check.py
python bipartite.py
python gap_check.py
python stress_consecutive.py
python stress_tight_diagonal.py
~~~

See [ordinary_lean.log](ordinary_lean.log), [lean_audit.log](lean_audit.log), [ordinary_check.log](ordinary_check.log), [bipartite.log](bipartite.log), [gap_check.log](gap_check.log), [stress_consecutive.log](stress_consecutive.log), and [stress_tight_diagonal.log](stress_tight_diagonal.log). [SHA256SUMS](SHA256SUMS) records SHA-256 digests for all files in this directory.

## Scope and prior work

- **Prior formalization context:** Kelly's (1957) vertex-reconstruction theorem for trees was previously formalized in Lean 4 by Eonwoo Yoo (November 2026). The Lean development here addresses **edge** reconstruction for non-tree cores with a single pendant leaf (`OrdinaryIsolatedMark.lean`), building directly on the finite-graph edge deck without Mathlib.
- **What remains open:** In the consecutive strip $A \ge 5, Q = A - 1, |N_C(p) \cap B| \ge 3$, the remaining open classes (outside the additional global hypotheses of `Gap.md`) are the doubly-tied tight diagonal for $A \ge 6$ ($d_H(p) = d_H(q) = A - 3$ with identical triangle and $\delta \ge 3$ rooted subgraph counts) and the single off-diagonal tuple $(5, 4, 2, 1)$. Lower degrees $A \le 4$, fewer than three bivalent neighbors, multiple leaves, and leafless graphs remain open. The general Edge Reconstruction Conjecture (Harary 1964) remains open.
