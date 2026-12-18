# Why the mixed cards need help

## The immediate reason to try them

Take the [bounded-core search](../2026-12-15_gnomon-interior-attempt/INDEX.md), keeping its original filters. Let $d$ be the minimum degree after removing isolates. The endpoint degrees of each deleted edge follow from the parent and card degree histograms. Bin the cards by these pairs.

| Name used here | Parent endpoint degrees |
|---|---|
| Selected | $d,\ge d+2$ |
| Floor | $d,d+1$ |
| Mixed | $d+1,\ge d+2$ |
| Double | $d+1,d+1$ |
| Safe | both $\ge d+2$ |

These are exhaustive for a hypothetical rival after the minimum-independence lemma. [probe.py](probe.py) instruments the existing final comparison in memory. It leaves the enumeration and all screening assumptions intact. It replays 1,043 cores through order seven and 11,302 at order eight, yielding 151 and 349 pairs tying on selected cards. Of these 500, 321 also have equal parent degree histograms, and 18 even tie on the parent list of each vertex's degree and multiset of neighbor degrees. [exact.py](exact.py) checks that all 321 pairs are nonisomorphic and really tie on the selected card multiset, then directly compares the other bins by full unlabelled card isomorphism including multiplicities.

| Card bin alone | Different among 321 | Identical nonempty | Both empty | Different among the 18 |
|---|---:|---:|---:|---:|
| Mixed | 321 | 0 | 0 | 18 |
| Double | 266 | 0 | 55 | 17 |
| Safe | 272 | 1 | 48 | 7 |
| Floor | 78 | 0 | 243 | 7 |

This measures a restricted, prefiltered list. Of the 321 pairs, 299 have $d=1$ and 22 have $d=2$. It is not an estimate of success in general. The two mixed ties under the cheaper neighbor-list signature both split under exact comparison. Files are [probe.log](probe.log), [ties.json](ties.json), and [exact.log](exact.log).

## A family defeating the extrapolation

**Proposition.** For every $t\ge0$ there are two connected nonisomorphic simple graphs with $12+60t$ vertices and $18+90t$ edges, having identical selected and mixed card multisets, both nonempty. Their floor and double bins are empty. For $t\ge1$ even the entire deck of degree-and-neighbor-list signatures agrees. An explicit three-branch subgraph count separates their ordinary decks.

Start with the Petersen graph on the ten two-subsets of $\{1,2,3,4,5\}$, edges between disjoint subsets. Use $12$ to denote $\{1,2\}$, and similarly for the other symbols. Replace each edge by a chain of $t$ copies of $K_4$ minus one edge. The two nonadjacent degree-two vertices of a copy are its terminals. Join one terminal to the first old vertex, the other to the next copy, and so on to the second old vertex, with single joining edges. At $t=0$ retain the original edge. Every vertex in this expanded graph has degree three. One old link now spans distance $L=3t+1$. Every permutation of the five symbols lifts, reversing chains as required.

Add a vertex $z$ joined to $12$ and $13$. Finally attach a single leaf $a$ to $14$ in $G$ and to $23$ in $H$. The occupied degrees are $1,2,3,4$. Removing the leaf edge gives identical cards. Removing either edge at $z$ leaves two pendant edges rooted at two intersecting two-subsets. For either choice of surviving root at $z$, a permutation of the five symbols fixes that root and takes $14$ to $23$. Thus both mixed cards agree, including multiplicities.

The degree-four vertices are the three distinguished old vertices. To see why the local signatures tie for $t\ge1$, observe that their distances **within the expanded cubic graph** are at least $2L$. For the parent list, their affected closed neighborhoods are disjoint. Each has the same underlying cubic neighborhood, and the roles of two neighbors of $z$ and one neighbor of $a$ occur in the same multiplicities. For a safe cut, the only changed lists are those of the endpoints and their neighbors. The changes in cubic-graph entries depend only on which distinguished vertices lie within distance two of an endpoint (the list at an endpoint's neighbor sees a second step), and whether an endpoint itself had an extra neighbor. At most one distinguished vertex is that close since $2+1+2<2L$ for $t\ge1$. If $a$ or $z$ has a changed list, its other neighbor, if present, is still degree four. The cubic graph is transitive on the ten old vertices. Thus the multiset of changes from cuts close to each distinguished site depends only on its role. The remaining cuts have the undecorated cubic changes. Formally one may start with the multiset of changes for all cubic cuts, subtract those in the three disjoint regions and add their decorated versions. This proves equality of the signature decks.

## A separating tensor

Count injective three-arm trees with common center and three arms of length $L$, whose three terminal images have degree four. The arms meet only at the center. No arm can use $a$ internally, and using $z$ internally would require two distinct degree-four vertices on that arm. At least one would be internal, impossible because all three degree-four vertices must be distinct terminals. All three arms are consequently in the expanded cubic graph. A center inside a link gadget cannot send disjoint paths through its two exits to three old vertices. An old center can reach a distinguished old vertex in $L$ steps only along a single original Petersen link.

The center must therefore be a two-subset disjoint from all three distinguished pairs. The first triple $12,13,14$ has no such center. The second triple $12,13,23$ has exactly one, $45$. The number of such trees is zero versus positive. The count of possible centers is one on the second side, not necessarily the number of embeddings.

This distinction is observable on the ordinary deck. Weight each terminal by the binomial coefficient choosing three more incident edges besides its used tree edge. On these degree-at-most-four parents this gives exactly the terminal indicator. The cost is at most
$$
3L+9=9t+12<90t+18=m.
$$
Expand by distinct edges and divide each aggregate card count by its number of surviving deletions. The graphs must differ on safe cards. This is a counterexample to **selected plus mixed sufficiency**, not to ERC. [challenge.py](challenge.py) checks explicit card isomorphisms, counts projected centers, and checks the signature decks for $t=0,\ldots,4$. See [challenge.log](challenge.log).
