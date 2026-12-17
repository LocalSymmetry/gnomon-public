# Exact cancellation on four, five and six edges

Fix a vertex set, a positive degree histogram, and $m$ edges. Work over the reals. The columns are the labeled simple graphs with that histogram. A column records its $m$ single-edge deletions in labeled row coordinates. Thus a dependency is exactly a real function on those graphs whose sum over each one-edge restoration is zero. No symmetry is assumed in computing this space.

**Finite result.** At four or five edges this kernel is zero. At six edges there are exactly two nonzero cases.

| Degrees | Dimension | Structure |
|---|---:|---|
| $1^3 2^3 3^1$ | 1 | A mixture of the two spiders with arm lengths $(1,2,3)$ and $(2,2,2)$ |
| $1^4 2^4$ | 35 | One path-parity product per unordered partition into two sets of four |

In particular the only possible six-edge case with one graph orbit of each sign is a union of two four-vertex paths. The spider relation is a genuine dependency which fails the orbit condition. This is a statement about the full labeled linear system, which is stronger than testing for pairs of unlabelled graph types with identical ordinary decks.

## Why the upper bounds are finite and reproducible

For full deletion sums and a common histogram, the following minimum-star argument applies to arbitrary real weights. Here is the pruning argument explicitly. Let the minimum degree be $d$. An edge between minima would force its own restoration by the two deficits. Next suppose a vertex of degree $d+k$ has $k+1$ minimum neighbors. Induct on $k$, starting with independence. Take those neighbors and the center as a star. Leave one spoke and delete the other $k$. The sum over all completions vanishes by summing the one-deletion identities with multiplicity $k!$ if using ordered deletion sequences. In the residual exactly one vertex must cross from degree $\le d$ to above $d$, by the degree histogram. It is one end of the remaining spoke. The $k$ deficient vertices must all become minima and cannot be joined to each other. Thus each gets one edge. If the promoted end receives $j<k$ of them, it has $j+1$ minimum neighbors, impossible by induction. Hence the only two possibilities exchange the center of the same star with the end of the remaining spoke. They have opposite weights. Every possible choice of center is forced by leaving its spoke, but any two centers must have opposite weights. Three centers give a contradiction.

Thus after deleting the degree-$d$ vertices the rest retain degree at least $d$. In particular each component has at least four vertices. For $d=1$ this rules out $K_2$ and the three-vertex path, and for $d=2$ a triangle has adjacent minima. Higher minimum degree suffices by simplicity. Hence $n\le4m/3$. This justifies both the enumeration range and the zero-column pruning of [small.py](small.py). The argument restricts potential dependencies. It does not delete any row constraints for surviving columns.

[blocks.py](blocks.py) uses the commuting swaps $(0,1),(2,3),\ldots$ to decompose the remaining matrix by their simultaneous signs. If $k=\lfloor n/2\rfloor$, each sign pattern with $h$ negative swaps has multiplicity $\binom{k}{h}$ up to relabeling. On a column orbit one variable suffices unless the stabilizer has a negative sign, in which case that orbit contributes zero. One representative equation per row orbit suffices because the deletion operator commutes with the swaps. This works modulo the prime 1,000,003 since the order of the swap group is a power of two. Each resulting rank over this field is a lower bound on rational rank by nonvanishing of a minor. Modular nullity therefore bounds real nullity from above. Products in the NumPy reduction are bounded by the square of the modulus, inside signed 64-bit arithmetic.

[blocks.log](blocks.log) includes all 25 nonempty filtered groups, with 27,612 surviving columns in total. Each line gives $m,n$, the degrees, original filtered column count, block dimensions, block nullities and weighted nullity. At seven vertices with histogram 1112223 the four dimensions are 1104, 1062, 1032, 1014 and only the last block has nullity one. At eight vertices the nullities 1, 0, 2, 3, 10 give $1+6\cdot2+4\cdot3+10=35$. The [direct control](small.log) independently eliminates unblocked systems up to 4,000 columns. [controls.py](controls.py) additionally checks every unpruned four-edge histogram.

## Matching lower bounds

For a spider with sorted arm lengths, list the center first and then each arm from the center outward. Give the labeled graph the sign of the listed permutation. For arms 222 this is well-defined because exchanging two length-two lists is even. Let $A$ be this function for 123 and $B$ the corresponding function for 222. Direct integer enumeration in [spider.py](spider.py) gives
$$
D A=2D B\ne0,\qquad f=A-2B.
$$
There are 5,040 and 840 states respectively. On the same 2,520 nonzero card rows the two weights are $(2,1)$ or $(-2,-1)$. See [spider.log](spider.log). Both graph types occur in each sign of $f$, so no vertex-permutation group can be transitive on either sign. Neither type alone supports a dependency.

On two disjoint paths of order four, fix an unordered partition of the eight labels into quartets. On each quartet use the sign of the order along the path, well-defined since reversal is even. These signs sum to zero on every one-deletion row on that quartet. Multiplying the two functions gives a dependency since every deletion is in exactly one part. Different partitions have disjoint supports, giving $\binom84/2=35$ independent vectors. This attains the upper bound. One product really has transitive signs under pairs of vertex permutations with total sign positive. This does not give two nonisomorphic uncolored graphs.

All programs here run locally with assertions enabled. The rank run requires NumPy.
