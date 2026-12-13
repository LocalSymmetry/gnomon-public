# What a prompt can see

**Gnomon research handoff · 13 December 2026 · AI-assisted work, open for review**

[Read the 14-page guide](Gnomon-Tensor-Guide.pdf) · [Download the interactive lab](https://raw.githubusercontent.com/LocalSymmetry/gnomon-public/main/preprints/promptable-invariants/lab/Gnomon-Tensor-Lab.html) · [Run the Python checks](Gnomon-Tensor-Checks.py) · [Browse the 17 model tests](models.md)

Save the HTML and open it locally. All demonstrations run offline. The guide contains the original paper links and theorem references on page 14. The two later notes add [error correction for indexed triples](../README.md) and [exact thresholds for anonymous samples](../moments/README.md). The general proofs are candidates for review. The computations below check stated finite cases.

## Start with the smallest example

Color nine objects with three colors. The size profiles $(4,4,1)$ and $(5,2,2)$ each yield twelve matching pairs. They give **eight** and **ten** matching triples, respectively. Any decoder seeing just the pair count and the same task prompt must return the same answer for both populations. Its worst absolute error on these two examples is at least one.

Keep an item's index until it has counted its own color class, then apply a nonlinear size indicator and sum over items. Dividing the total for size $t$ by $t$ recovers the number of classes of that size. The first two pages implement this change of order. Among all 19,683 three-color assignments, the best pair-count-only predictor gets 17,037 triple counts correct. The indexed circuit gets all 19,683.

## Which result applies?

| Information available | What it supports | Limit |
| --- | --- | --- |
| Full equality matrix, nine items, three available colors | Twelve size profiles including empty classes. Twelve real prompt coordinates suffice and are necessary for all bounded invariant scalar tasks. | The lower bound assumes one fixed finite ReLU network and one common prompt per task. A single count can use a shorter formula. |
| One bit per indexed triple, nine items, at least nine available colors | Thirty size profiles become 29 distinguishable cases. A fixed ReLU decoder needs 29 coordinates for arbitrary tasks on this quotient. | All equal and all distinct give the same zero table. More generally $2e+s<n-2$ guarantees decoding at $n\ge6$ for $e$ entry flips and $s$ known erasures. |
| Exact anonymous equality law for $k$ sampled distinct items, population size known | Equivalent to positive power sums through $k$. First failures for orders two through six occur at populations 6, 14, 28, 48 and 90. | The number of occupied classes is absent. The seventh first failure is bracketed by 103 and 150 inclusive. |
| A continuous function's values on a regular grid with spacing $h$ | Multilinear interpolation has sharp worst-case error $Lh\sqrt{d}/2$ for $L$-Lipschitz functions in Euclidean distance on the unit cube. | This evaluator uses multiplication and a growing table. Its resource model differs from that of the fixed finite ReLU result. |

The prompt specifies the task across inputs. If a representation sends two inputs to the same point, a task that separates them cannot be recovered by extending the task prompt alone. This explains why the first design decision is which indices to keep through the first nonlinear step.

## Proof tools and failed shortcuts

| Guide | Reusable move | Check before relying on it |
| --- | --- | --- |
| 2–4 | Use a finite union of affine subspaces for the prompt lower bound. For grid error, compare the two signed distance functions with identical nodal data. | Fix the network, loss and information budget before comparing dimensions, precision or bit cost. |
| 5–6 | Place four terminals on a square. A geometric price separates a crossed target from two uncrossed resources for alphabet size at least six, despite all cut ranks passing. | A single matrix slice already excludes one-copy conversion at size three. The geometric bound adds a rate constraint across copies. |
| 7 | For a nonzero minor, combine divisibility with an upper bound on the determinant from row norms. | Keep the real norm error, denominator bound and divisible error separate. A bound on one cut need not work for many summands. |
| 8 | For the four-column examples over the field of seven elements, compare two relative permutations up to simultaneous conjugacy. | Every Euclidean placement ties for parameters two and three. The transition test distinguishes them with sites fixed under independent symbol permutations. |
| 9 | For a synthetic one-hot map, rank counts occupied colors. The fourth singular-value moment counts pairs after normalization. | Permuting items preserves every frequency while changing which named pairs match. Identifying a frequency and identifying a pair are different tasks. |
| 10–14 | Track which transformations each cited result permits, then look for a small counterexample to a proposed transfer. | The guide summarizes selected manuscript arguments. The finite checks do not validate the manuscripts or reproduce the full iWSP search process. |

## Reproduce the checkpoint

Run from this directory with Python 3.10 or later, assertions enabled. The standalone lab checks require only the standard library.

```sh
python3 Gnomon-Tensor-Checks.py > actual.txt
diff -u expected.txt actual.txt
(cd .. && python3 check.py && python3 prompt.py)
(cd ../moments && python3 witnesses.py)
```

[Expected lab output](expected.txt) includes the exhaustive nine-object comparison, order witnesses, triple tables through nine objects, grid and square controls, and 300 shuffled tables. The indexed decoder has a [separate test record](../results.txt) covering 353,702 error and erasure cases on six objects and 600 seeded boundary cases. The [moment reproduction instructions](../moments/README.md#4-reproduction-and-limits) include the C++ separation checks and memory requirements. The browser version and the Python implementation use different shuffles.

## Where to resume

1. **Give the decoder the occupied class count.** The two 90-item witnesses have nine and ten classes. Require equal lengths with positive parts and repetitions allowed. Page 3 already gives equal-length examples at every order. Their minimum masses remain to be established. For a candidate mass, exhibit a pair and rule out ties one mass lower. Padding both sides with ones preserves equal lengths.
2. **Reduce the number of indexed triples.** The current theorem assumes a complete table before damage. Determine which observation designs retain the guarantee. Distinguish isolated entry errors from an annotation error affecting many triples.
3. **Fix a smaller task family.** Compare additive class rewards with an arbitrary profile lookup table. Count real prompt coordinates, stored bits and circuit size separately.

No external service is required to replay this checkpoint. The model tests use public descriptions and synthetic controls. They establish no prize solution or security claim.
