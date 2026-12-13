# Edge reconstruction at cycle rank three

**LocalSymmetry / Gnomon · 12 December 2026 · AI-assisted preprint, v1**

**Status — proof candidate under review.** The complete theorem has no Lean certificate. We welcome independent checking of the mathematical reductions and the finite computation. This deposit records the argument at this revision. Priority and independent human review remain open.

[Read the illustrated paper (PDF)](Gnomon-Rank-Three.pdf) · [Read on GitHub](Proof.md) · [Inspect the computation](exact.json)

## Claim under review

Let $G$ be a connected finite simple graph with $|E(G)|=|V(G)|+2$. If a finite simple graph $H$ has the same multiset of unlabelled single-edge-deleted cards, then $H$ is isomorphic to $G$. Every card keeps all vertices, including isolates. The rival can initially have any order and need not be connected. The claim concerns cycle rank three only.

The key step compares two restorations. Truncating a rooted tree and then truncating a copy of its predecessor forces three distinct positions onto a single cycle of a core automorphism. The proposed proof uses the limited list of possible core symmetries at this rank and reduces the remaining small cases to a finite enumeration.

## What Lean checks

* [Graph.lean](Graph.lean) defines the target as `Gnomon.Graph.RankThreeERC`. It proves the order and edge count comparison for nonempty decks, connectedness of the rival in the relevant range, the reduction to connected rivals and the case of at most four vertices, including an explicit connected $K_4$.
* The same file now proves the edge-subset counting rule of §1. For any two graphs on the same vertex and edge carriers with equal decks, `Gnomon.Graph.Counting.proper_count` gives the same number of selections of any proper edge size satisfying any isomorphism-invariant test. `proper_shape` specializes this to a graph shape padded with isolates. The proof counts each edge subset once, with no factor for automorphisms.
* [Structural.lean](Structural.lean) proves `ERC.forcedCycle`. Starting with matched truncations, equal inventories on the source orbit, a size decrease, an inequivalent rival and transport between its representatives, it derives both swaps and the ordered three-position cycle. The pointed cycle has period at least three.
* The graph-to-decoration argument supplying these hypotheses remains to be formalized. So do the cut and restoration arguments, the remaining symmetry cases, the binary marks and the exhaustive boundary check. **Lean does not prove the stated claim in this release.**

## Reproduction

With Python 3.10 or later, assertions enabled, and Lean 4.33.0 available through Elan, run these commands from this directory. The Lean files import only `Init`. The computation uses only the Python standard library.

```sh
python check.py --lean-only
python check.py
```

The second command repeats the Lean checks, runs the three Python programs in a temporary directory, and compares the generated data to [exact.json](exact.json). For a Python-only run, execute `python exact.py`, then `python trees.py` and `python burnside.py` in a fresh writable copy of this directory. The first program rewrites the JSON there.

| Boundary family | Representatives | Unresolved after the final test |
| --- | ---: | ---: |
| Leafless | 28 | 0 |
| One direct leaf | 58,846 | 0 |
| Two direct leaves | 908,086 | 0 |

[exact.py](exact.py) enumerates the reduced families, using exact tuple comparisons for the last cases. A tied invariant never establishes isomorphism. [trees.py](trees.py) checks the ten path ties with the five-edge tree of arm lengths 2, 2 and 1. [burnside.py](burnside.py) takes the same fifteen kernels and separately checks the counts in all 57 nonempty cells by family and order. These tests leave the mathematical reduction to the enumerated families for review.

## Where to focus a review

1. In §§1–3, do the full-core counts recover the required inventories, and does peeling identify every retained root?
2. In §§4–8, do the exceptional actions and tied thread lengths admit any additional restorations?
3. In §§9–10, do the gap tests, group generators and path counts cover every remaining rival?

## Related reading

The settings of [Bondy (1969)](https://msp.org/pjm/1969/31-2/pjm-v31-n2-p02-s.pdf), [Manvel and Weinstein (1978)](https://doi.org/10.1002/jgt.3190020105) and [Krishnamoorthy and Parthasarathy (1981)](https://doi.org/10.1017/S1446788700017201) concern vertex reconstruction. They provide context for the use of separability, rooted branches and symmetry. This preprint uses edge cards. The references are a starting point for a literature review.
