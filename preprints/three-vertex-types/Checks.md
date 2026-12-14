# Finite checks of the three-type rule

All computations compare trees up to isomorphism. The final vertex selector reads only the target. It never consults the rival list or the energy when choosing deletions. These tests supply finite evidence, not a proof for unbounded order.

## Final checks

| Orders | Method | Coverage | Rival matches beyond the stated exception |
|---|---|---:|---:|
| 3–18 | [Python census](bound.py) and [output](bound.log) | 205,002 trees | 0 |
| 19 | [Centroid enumeration](extend.cjs) and [output](extend.log) | 317,955 trees | 0 |
| 20 | Centroid enumeration plus [equal-half check](mirror.py) | 822,779 plus 286 trees | 0 |
| 4–26, even only | [Equal-half output](mirror.log), overlapping smaller orders | 20,298 targets and 369,641 distinct rival trials counted within targets | 0 |

The first three rows cover **1,346,022** different target trees. The last row is a separate stress test and should not be added. The order-six double star and the spider have degree-square sums 22 and 20. The output records the ordered pair. No other pair survived.

**Python.** NetworkX generates one tree per unlabelled type. [census.py](census.py) computes a balanced-parenthesis code by rooting each component at the middle vertex of a longest path, or recording the sorted rooted halves at its middle edge. [oriented.py](oriented.py) handles the unique centroid. [bound.py](bound.py) supplies the other cases and intersects lists of all parents containing the selected types. On small orders it also compares the actual vertex-deleted forests with the general NetworkX isomorphism algorithm. The independent lower-bound [permutation generator](cert.py) uses graph isomorphism on survivors. Its output is embedded in the Lean file, which checks it directly.

**JavaScript.** Generate rooted trees up to order ten as multisets of smaller rooted trees. A unique-centroid tree is specified by its branch multiset with maximum order strictly below half. Two-centroid trees are unordered pairs of rooted halves. Every tree is entered as a rival under each different centroid deletion. A requested centroid must match a centroid by component size, so only the corresponding bucket needs to be searched. In the case of unequal unary halves the JavaScript implementation can request an additional leaf card. The written proof in Section 3 only needs both centroid cards in that case. Reroot each component toward its largest child to canonicalize it. Binary parenthesis codes, using one opening and one closing bit per vertex, fit exactly in a JavaScript number at the tested sizes. This is a second implementation with different tie choices. The output column other_target counts the omitted target rows, **not** omitted rivals.

**Equal halves.** The path and the equal halves with a unary root need not use a centroid as one of the selected cards. Their rows excluded by JavaScript are covered by the Python equal-half check. It independently enumerates all rootings of every half up to order thirteen, joins identical copies by an edge, and tests *all* possible tree rivals from a selected leaf deletion by attaching a fresh leaf at each vertex of the card. This includes asymmetric and single-centroid rivals. The script imports the same selection rule from [bound.py](bound.py).

## Two ways a plausible choice of cards can fail

* At order nine a centroid with branch orders 4, 3 and 1 can lose information when the four-vertex branch shrinks into a tie with the three-vertex branch. Section 2b of the [proof](Proof.md) requests the root and a test leaf of the large branch in this case.
* Put four internal path vertices between two forks, each with two pendant leaves. A competing tree can move a leaf to the second internal vertex from the untouched fork and still match the originally proposed leaf, fork and path-neighbour cards. The move destroys the equal split. This is the reason for the centroid substitution in Section 5 of the [proof](Proof.md).

## Reproduction

The Python checks use NetworkX 3.6.1. The JavaScript check uses only Node.js built-ins. Tested with Python 3.14 and Node.js 24. From this directory, with NetworkX installed, run

```sh
python -X utf8 bound.py 18
node --max-old-space-size=2304 extend.cjs 20
python -X utf8 mirror.py 13
python -X utf8 cert.py
```

The last command generates the permutations for the ten-vertex example. The Lean proof checks the stored maps without Python. Generator order can change indices or which valid permutation is returned. Keep the JavaScript limit at 20 because the rooted tree table ends at order ten.

In [bound.log](bound.log), columns 1, 2 and 3 count distinct card types selected for a target. They need not give the minimum possible number. The column `fail` counts surviving ordered nonisomorphic pairs, including the known six-vertex example. The column `equalE` counts survivors with equal sums of squared degrees. In [mirror.log](mirror.log), `rivals` counts all distinct reattachments tested up to isomorphism within each target, excluding the target itself. In [extend.log](extend.log), `rivals` counts surviving pairs only.

## How often the local criteria apply

[criteria.py](criteria.py) enumerates the target trees through order 17, using only their adjacencies to test the hypotheses of [Section 8](Proof.md#8-when-two-cards-force-the-degree-distribution). Run `python -X utf8 criteria.py 17` to reproduce [criteria.log](criteria.log). The columns are nested. Each row counts a target at most once per column.

| Column | Meaning | Targets from 3 to 17 vertices |
|---|---|---:|
| trees | All unlabelled trees | 81,135 |
| moments | A leaf and another deletion satisfy the hypothesis forcing the degree distribution | 80,998 |
| three | The same condition holds and some card separates former neighbours by residual degree | 33,184 |
| two | One of the two chosen vertices can also provide that separation | 33,139 |
| unique_parent | A leaf in the pair can provide that separation | 29,221 |

Thus the two-card degree argument applies to 48,589 of the 48,629 trees at order 17. The remaining 40 fail its hypothesis. They need not have rivals. Likewise, the gap between the three and two columns measures the reach of this particular test. The minimum number of types could be smaller. These tallies overlap the full census and are separate from Lean’s general implications.
