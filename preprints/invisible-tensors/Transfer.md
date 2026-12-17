# From the signed equations back to an ordinary edge deck

Here is a way to use the results without being given a labeled deck. The conclusion excludes certain interiors of hypothetical simple-graph rivals. It does not prove every rival has such an interior.

## Threshold theorem

Suppose two nonisomorphic simple graphs with the same multiset of spanning edge deletions and at least four edges. Fix a parent, a degree threshold $h$ and the induced graph $J$ on
$$
L=\{v:\deg(v)\le h\}.
$$
Let $b=|E(J)|\ge4$. Assume $J$ has no isolated vertices on this very set $L$. Then all of the following are necessary.

* $J$ cannot be a tree.
* If $J$ is a disjoint union of two paths, both must have order four.
* If $J$ is a forest, every component of minimum order is a four-vertex path. In particular a forest of equal-order trees must consist entirely of four-vertex paths.
* $b$ cannot equal four or five. At $b=6$ the only possibility is two disjoint four-vertex paths.
* Let $K$ be the group **induced on $L$** by all permutations preserving $L$ and the entire frozen exterior, which includes edges from $L$ to its complement. If $K_+,K_-$ stabilize one interior graph of each sign, then
$$
[K:K_+]+[K:K_-]\ge 2^{b+1}.
$$
In particular $|K|\ge2^b$. This is stronger by a factor of two in order than the basic counting test. Exterior permutations fixing every vertex of $L$ do not count.

## Proof

Take the difference of the uniform measures on the two labeled graph orbits. It obeys every labeled restoration sum by symmetrizing the actual edge decks. No matching of labels between cards is fixed. The ordinary degree histogram is common by proper star counts, with the star case separately recognized by pairwise incidence. Use the threshold restriction as follows.

Freeze all edges and nonedges off the internal pairs of $L$ and require the same threshold set. Deleting an internal edge drops both endpoints to residual degrees at most $h-1$. The parent and card degree tails determine the multiset of residual degrees to raise. Thus any supported restoration uses two vertices of $L$ of residual degrees at most $h-1$, keeping $L$ unchanged. This proves all one-edge equations for the restricted function. Both signs survive, and any map between two states of one sign preserves $L$ and the frozen exterior, so each sign is one $K$-orbit.

Sum the restricted signed equations over labeled cards of any one abstract interior type. The total positive and negative masses cancel by summing over all cards, and are nonzero. Dividing by them proves equality of the ordinary interior edge decks. Hence their degree histograms agree and both have no isolates. If one is a tree or a disconnected forest the two interior types coincide. One way to justify this last step is Greenwell's recovery of the vertex deck for at least four edges and no isolates, recalled in [Theorem 1.6 here](https://www.sciencedirect.com/science/article/pii/S0012365X23004399), followed by [Kelly's reconstruction results for trees and disconnected graphs](https://mathworld.wolfram.com/GraphReconstructionConjecture.html). Isomorphism of the uncolored interiors alone would still permit different attachments.

Apply [Trees.md](Trees.md), [TwoPaths.md](TwoPaths.md), [Small.md](Small.md) and [Graphs.md](Graphs.md) to the same restricted function. In the six-edge spider case each sign would have to contain two nonisomorphic graph types. A single orbit cannot do so. The index sum counts the two disjoint sets of actual labeled interiors in this slice, proving the last assertion.

## Exact symmetry test for the surviving equal-component forest

Suppose an interior consists of $k$ copies of $P_4$. Fix the exterior group $K$ on its $4k$ vertices. Here is an if-and-only-if test for the **interior** equations. For a partition $\mathcal P$ into quartets let $K_{\mathcal P}$ preserve that partition as an unordered family. For an ordering of the paths within those quartets use the sign of the concatenated vertex list. This sign is well-defined since both reversing a path and interchanging whole quartets are even.

A nonzero $K$-invariant deletion kernel vector with one $K$-orbit per sign exists exactly when some partition satisfies both conditions.

1. $K_{\mathcal P}$ contains only even vertex permutations.
2. $K_{\mathcal P}$ acts transitively on each of the two sign classes of path orderings on that partition.

Indeed [Trees.md](Trees.md) gives one sign line on each partition. Every active partition has states of both signs, so all active partitions form one $K$-orbit. Invariance of the line's coefficient at an active partition requires condition 1, and transitivity within it gives condition 2. Conversely choose coefficient one there and transport the coefficient by the sign of each transporting permutation. Condition 1 makes the result well-defined. Condition 2 gives precisely one orbit per sign. This also forces $|K_{\mathcal P}|\ge 12^k/2$. For a single quartet the group must be $A_4$ since a subgroup of $A_4$ transitive on six objects has order six or twelve, and there is no index-two subgroup of $A_4$.

If this partition occurs at threshold $d+1$ with parent minimum $d$, all $4k$ vertices have external degree exactly $d-1$. Each appears both as a tip and in an internal path position, and both resulting total degrees must stay in $\{d,d+1\}$. Consequently the parent has exactly $2k$ minimum vertices. Exterior deletions still impose additional equations.

## More general product bound

For any closed two-orbit deletion system on graph edges, partition the positions into invariant blocks, each with at least four occupied edges. Occupation numbers agree by the one-point containment sums. Freeze all blocks except one as in a supported state. Every supported restoration in that block stays there, and each sign is transitive under the frozen stabilizer. The two signs in each fiber have equal interior decks by the same summation as above. With two or more blocks, the projections to one block form one common orbit of the original group, since the other blocks permit a deletion leaving this projection unchanged.

Suppose each block graph covers its own specified invariant vertex set, with no other endpoints. Its fiber then has size at least $2^{b_i+1}$ where $b_i$ is its edge count. With $l$ such blocks and total order $b$, the full support has size at least $2^{b+l}$. To see this, reveal the blocks successively. At each partial assignment with a full extension, freeze the other blocks as in that extension to produce at least $2^{b_i+1}$ available choices for the next block. Multiply these bounds. This reasoning does not require statistical independence.

## Limits

An isolate inside a threshold set cannot simply be discarded. Its label may vary among completions. The same issue arises for a component whose position set cannot be frozen. Selected cards or safe cards alone do not imply the complete internal equations used here. Likewise, an arbitrary restriction fixing extra positions need not retain transitivity on each sign. These are separate checks in any application.
