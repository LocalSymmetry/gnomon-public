# A doubled support bound for actual graph configurations

A consequence of [the factor theorem](Factor.md). Written proof under review. The transitive-position step uses the binary trade classification cited there. The conclusions apply to a fixed exterior only if the full single-deletion sums and sign symmetries survive that restriction.

## Statement

On a fixed set of $n$ vertices, take a nonzero real signed function on simple graphs with $m\ge4$ edges. Require all four conditions.

1. For every labeled $(m-1)$-edge set, the sum over its one-edge extensions is zero.
2. Some group of vertex permutations preserves the function and is transitive separately on its positive and negative supports.
3. All supported graphs have the same degree histogram.
4. Every supported graph covers all $n$ vertices.

Then the total number of supported graphs is **at least $2^{m+1}$**. The group need not be transitive on vertices or on available edges. It need not be the full symmetric group. In particular the conclusion applies when the two types are distinguished only by exterior data. The lower bound concerns total support. It does not assert that each sign always has $2^m$ members.

## Proof

Suppose the support is smaller. Apply [Factor.md](Factor.md) on the used edge positions. We get independent pairs and a pair-free residual of order $r\le4$. Let $P$ denote the set of residual edge positions and $p=|P|$. Every residual choice occurs with every orientation of the paired factors.

Call a pair of incident alternative edges a spoke. It has a center and two moving tips. Write $s$ for the number of spokes. At any fixed residual state the degree vector is an affine function of the independent bits. Its squared norm is constant by the degree histogram. The mixed second differences say that the degree changes from distinct bits are orthogonal. For spokes the changes are differences of coordinate vectors at their tips. Thus their tip pairs are disjoint and $2s\le n$.

Let $Z$ consist of vertices incident to an edge in **every** residual word. Every vertex outside $Z$ must be the center of a spoke. Otherwise pick a residual word missing that vertex and orient every pair to avoid it. This contradicts coverage. Therefore
$$
n-|Z|\le s\le n/2,\qquad |Z|\ge n/2.
$$
In particular $r>0$, so $r\ge2$ by the factor theorem. Every vertex of $Z$ meets at least three distinct residual positions. Indeed each residual position occurs in at most half of the words, by transitivity within its orbit and the quota bounds in the factor theorem. Two positions covering every word would then be complementary. The set $Z$ is invariant under the residual group, which still acts by vertex permutations. The initial projection bound $2m\le\binom n2$ gives $n\ge5$, hence $|Z|\ge3$.

### Two orbits cannot cover enough vertices

In this case each orbit contains three or four edges. For each $z\in Z$ either at least three incident positions lie in one orbit, or at least two lie in each. To see this, if at most two lie on each side and at most one on one side, the latter side has avoiding choices of at least two labels. The other side has an avoiding choice of at least one label. The two choices can have distinct labels, giving a residual word missing $z$. Here the labels are those in the last section of Factor.md.

Each orbit is an edge-transitive simple graph with at most four edges. If some vertex has degree at least three in it, that orbit is a star. Indeed all edges have the same endpoint degree pair, and two or more vertices of degree at least three are impossible with four edges. Thus only the star center has degree at least two on that side, and at most one further vertex can have degree at least three on the other side. This would give $|Z|\le2$.

Otherwise every $z\in Z$ has degree at least two on both sides. On any chosen three such vertices each orbit must then have at least two internal edges, since their degree sum there is at least six and the orbit contains at most four edges. Two disjoint edge sets cannot supply four different edges on three vertices. This rules out two orbits.

### The single-orbit residual is very small

For $r=2$ we have $p\le6$. Indeed its even number of states is at most six and each used position belongs to at least two states. For $r=3,4$ the following bounds hold.
$$
r=3\ \Longrightarrow\ p\in\{6,7\},\qquad r=4\ \Longrightarrow\ p=8 .
$$
Here are the details to avoid extending any prior theorem beyond its stated range. The minimum cube is excluded by pair-freeness. The support of a simple trade strictly between minimum and twice minimum is the symmetric difference of two intersecting binary affine $r$-flats by Lemma 11, Corollary 25 and the proof of Proposition 17 in [Ghorbani et al.](https://arxiv.org/abs/1810.02296), at strength $r-1$. If their intersection has positive dimension, its direction is precisely the group of translations preserving the support, as in [Step 2 of the inverse proof](Transitive.md). Transitivity on positions implies every coordinate varies under these translations. The mean word weight is therefore $p/2=r$.

If the intersection is a point, the two flats are intrinsic. Any third $r$-flat meets the support in at most $3\cdot2^{r-2}$ points, since its intersections with the first two have dimensions at most $r-1$ and cannot both be hyperplanes when $r\ge3$ and the original directions have trivial intersection. Each original flat meets the support in $2^r-1$ points, which is larger. The common point is fixed under all position permutations preserving the support and is all zeros or all ones. All zeros would give $2^{r-1}\mid r$ by summing the weights over a flat, impossible here. For all ones let $b$ count the varying coordinates of one flat. Summing complementary weights gives
$$
(2^r-1)(p-r)=2^{r-1}b,\qquad b\le p.
$$
Thus $p=r+2^{r-1}u,\ b=(2^r-1)u$ for a positive integer $u$. This forces $r\ge (2^{r-1}-1)u$, leaving only $r=3,u=1,p=7$.

### Only a four-vertex position graph remains

Every residual edge has the same number of endpoints in $Z$. One or fewer would give $3|Z|\le p\le8$, impossible. Thus both endpoints belong to $Z$. The residual position graph on $Z$ is edge-transitive and has minimum degree at least three. If it is not regular it is bipartite between the two endpoint degree classes and needs at least nine edges. If regular, with at most eight edges and minimum degree three, it must be $K_4$ by the degree sum. Hence $p=6$, ruling out $r=4$. At $r=2$ only three perfect matchings cover four vertices, fewer than the four required words.

We are left with $r=3$. Every residual graph on these four vertices is either a star or a path. Since $m\ge4$ at least one paired factor exists. Any two residual words can be extended to the same sign by orienting the factors. The resulting vertex permutation between them must preserve the intrinsic set of paired positions and hence the residual graph type. All residual words are therefore isomorphic. Only four stars exist, whereas the noncube requires at least twelve words. It follows that the residual consists of **all twelve labeled paths**.

No spoke can have a tip in $Z$. For tips $v,w$, hold the other paired choices fixed. The square-degree identity says that $v,w$ have equal degrees before inserting the spoke. Their difference of residual degrees must be constant as the path varies. This fails for any two distinct vertices if at least one is in $Z$, because every internal pair of vertices occurs among the twelve paths. Hence all $2s$ tips lie outside $Z$. But every vertex outside $Z$ must be a center, so $2s\le n-|Z|\le s$. This forces $n=4$, contradicting $n\ge5$.

This proves the bound. The cutoff $m\ge4$ matters. The twelve paths on four vertices signed by the parity of the path ordering form a trade, with the alternating group transitive on each sign. Reversal is even. The support is smaller than sixteen.
