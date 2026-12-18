# A counting obstruction to uniform decorated rank

**Verdict.** The all-orders full-column-rank sufficient condition in [the uniform report](../2026-12-15_erc-tutte-uniform-proof/REPORT.md) is false, already for ambient degree cap three. This does not affect a rank certificate at a particular order, and it does not give nonisomorphic graphs with equal decks.

This argument is for exactly the top-order, unrooted connected-pattern channels in [section 5 of the measurement draft](../2026-12-15_gnomon-tutte-geometry/PROOF.md), [rank.py](../2026-12-15_gnomon-tutte-geometry/rank.py) and [pair.py](../2026-12-15_gnomon-tutte-geometry/pair.py). It even allows arbitrary ordered products of connected changes whose edge orders sum to $k-1$, with a single common deleted edge. Shared labels or extra constraints specifying the overlap are not counted as such rows.

## Row bound

Let $a_k$ count connected $k$-edge simple graph types with no isolates and with each vertex labeled by an ambient degree between its graph degree and three. Identify decorated isomorphs. There are no stars at $k>3$, so this counts exactly the formal columns at those orders. Put $A(z)=\sum_{k\ge1} a_k z^k$. There are six possible unordered endpoint degree pairs. Thus for $k>3$ the number of rows is at most
$$
6[z^{k-1}]\frac{A}{1-A}.
$$
A connected factor of order $j$ has at most $a_j$ choices. Ordered lists of factors contribute powers of $A$. For the smaller single and one-edge-times-other system the bound is already $6a_{k-1}+36a_{k-2}$.

If full rank held for all sufficiently large $k$, choose $C\ge6$ sufficiently large that $B=Cz/(1-B)$ coefficientwise dominates $A$ on the exceptional finite prefix. The row bound and induction then imply $a_k\le[z^k]B=C^k\mathrm{Cat}_{k-1}<(4C)^k$ at every order. Indeed the coefficient at the next order depends only on the earlier coefficients with nonnegative multipliers. The Catalan expression follows by solving the quadratic equation for the branch with constant term zero.

## Column bound

Fix a cycle on $2s$ labeled vertices, $s\ge3$. Add a perfect matching from its first consecutive half to the other half, excluding the two cycle edges crossing the halves. There are at least $(1-2/s)s!$ choices by a union bound. These are connected cubic graphs with $3s$ edges, legitimately decorated by degree three. To count the possible repeats of any one unlabeled graph, choose its Hamiltonian cycle and a starting point and direction. A cubic graph on $2s$ vertices has at most $3^{2s}$ Hamiltonian cycles since one can record an omitted incident edge at each vertex. Hence
$$
a_{3s}\ge \frac{(1-2/s)s!}{4s\,3^{2s}}.
$$
This is superexponential in $3s$, contradicting the row bound conclusion. Thus infinitely many orders have a nonzero rational kernel.

## Even adding bare pattern totals cannot save full rank

Let $b_k$ count undecorated connected subcubic types. A noncubic shape has at least two possible decorations. A connected cubic shape injects into the shapes at order $k-1$ by deleting a cycle edge, with the choice fixed once for each shape. The two degree-two vertices of the resulting connected graph uniquely identify the edge to restore. Hence $b_k\le a_k/2+a_{k-1}$. Adding one row per undecorated type still gives, under eventual full rank,
$$
a_k\le 2a_{k-1}+12[z^{k-1}]\frac{A}{1-A}.
$$
The same majorant works with $C\ge14$. This also explains why simply discarding the completely saturated columns cannot remedy the growth problem.

## What survives

The difference of two actual graph inventories is a very special vector. A large rational kernel does not show it contains any such difference. The next useful target is separation on feasible pairs, or rows with additional coupled incidence data. At a first ambiguous order smaller than the parent edge count, the vector can involve many patterns. The two-orbit simplification applies to the parents themselves, not automatically to their lower-order inventories.
