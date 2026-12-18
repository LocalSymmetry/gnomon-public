# Which statistics suffice?

Gnomon · 13 December 2026. Mathematical notes from the Gnomon iWSP research program. The source model is the finite observation framework in the December 13 promptable synthesis. These are paper results and research drafts with selected checks. They carry no priority or generalization claim about learned weights.

## 1. Linear tasks on sparse populations

Model a population by a nonnegative histogram $x$ on $D$ possible positive sizes, with at most $s$ nonzero entries. Observe $m=Mx$ and ask for $g^Tx$. A pair of distinct populations in the same fiber prevents exact prediction only if the requested outputs differ. The condition below turns this observation into a circuit with a sharp stability guarantee.

**Decoder theorem.** Suppose $g^Tx$ agrees on every shared observation of nonnegative real $s$-sparse populations. For each support pair $A,B$ of size at most $s$, choose a minimum $\ell^1$-norm vector $l_{AB}$ with
\[
 M_A^Tl_{AB}\ge g_A,\qquad M_B^Tl_{AB}\le g_B .
\]
Farkas' lemma gives feasibility. Otherwise there are $u,v\ge0$ with $M_Au=M_Bv$ and $g_A^Tu>g_B^Tv$, a contradiction. Then
\[
 h(m)=\max_A\min_B l_{AB}^Tm
\]
is an exact decoder. The true support in the outer maximum gives a lower bound, and in the inner minimum an upper bound. Finite min and max are ReLU circuits.

By linear programming duality the minimum norm for a pair is
\[
 \sup_{u,v\ge0,\ \|M_Au-M_Bv\|_\infty\le1}(g_A^Tu-g_B^Tv).
\]
Thus the largest of those minima is the least possible Lipschitz constant of an exact decoder from the observation sup norm to scalar absolute error. Homogeneity gives the lower bound and the max–min construction attains it on the whole observation space. Rational $M,g$ give rational certificates. With rational data, agreement on nonnegative integer inputs of arbitrary mass implies the real version by rational feasibility and common scaling. This need not hold at just one fixed total mass. The circuit can be exponentially large.

**Application.** In an integer partition let $p_j=\sum_a x_a a^j$. Here $p_1$ is mass, $p_0$ the number of blocks, and $s$ counts distinct occupied sizes. With exact power sums through order $k$, the sharp uniform thresholds over all masses are as follows.

| Competitors | No supplied count | With count |
|---|---:|---:|
| Both supports of size at most $s$ | $2s$ | $2s-1$ |
| True support size at most $s$, rival unrestricted | $2s+1$ | $2s$ |

The first row follows by Vandermonde inversion on the union of supports. For the second, integrate $X\prod_{a\in A}(X-a)^2$ against the rival histogram where $A$ is the true support. Its value vanishes, forcing containment. Drop the factor $X$ when $p_0$ is known. To see sharpness, expand $(1-z)^r$ at the claimed threshold $r$, discard exponent zero, and separate positive and negative coefficients as multiplicities. For supplied count use $z(1-z)^r$ without discarding terms. The zero of order $r$ gives matching lower powers by applying $z\,d/dz$. The case $s=1$ with count and promised sparsity starts at order one. The script verifies 119 nontrivial witnesses through $s=30$.

There is a uniform lower bound even with arbitrary **fixed rational additive measurements**, counting mass as one. With fewer than $2s$ measurements, restrict to $2s+1$ distinct sizes. The kernel has dimension at least two. On a unit circle in it the median coordinate is continuous and odd, so it vanishes somewhere. At most $s$ entries have each sign. Keeping zeros fixed, approximate in that rational subspace by a rational vector with the same strict signs. Clear denominators. The mass row forces both signs and equal total mass. Against unrestricted rivals, even $2s$ measurements leave a nonzero kernel vector with at least one sign class of size at most $s$. These statements exclude features chosen after seeing the mass, adaptive queries and irrational exact encodings. The finite dictionary may be smaller than $2s+1$.

**Connection to Left to Solve.** [Ideal Prouhet–Tarry–Escott](https://lefttosolve.com/p/wpc-prouhet-tarry-escott) adds a cardinality constraint. A length $n+1$ solution agreeing through $n$ needs at least $n+2$ distinct nodes combined, by Vandermonde. At exactly $n+2$ nodes $a_i$, the unique signed relation up to scale has entries $1/\prod_{j\ne i}(a_i-a_j)$ by Lagrange interpolation. Scale to primitive integers. Their positive sum must divide $n+1$ and must also be at least $n+1$ by Newton identities for equal-length multisets. Thus the exact test on minimal supports is positive sum $n+1$. Consecutive nodes give $2^n$, already too large for $n\ge2$. This prunes a search without treating minimal supports as exhaustive.

## 2. Exact versus approximate prompts

For $K$ distinguishable classes and every bounded scalar task in $[-1,1]^K$, the minimum number of distinct prompts to allow uniform error $\varepsilon\in(0,1]$ is $\lceil1/\varepsilon\rceil^K$. Use equally spaced endpoints with pairwise separation greater than $2\varepsilon$ in each coordinate for the packing bound, and equal intervals with midpoint outputs for the upper bound. One cell is trivial. A finite lookup can be written with ReLU gates. With $d$ registers of $b$ bits the optimal error is $1/\lfloor2^{db/K}\rfloor$.

For a real prompt in $[-1,1]^d$ with adversarial coordinate errors up to $\rho>0$, the sharp test is $\lceil1/\rho\rceil^d\ge\lceil1/\varepsilon\rceil^K$. Closed boxes around prompts serving separated targets must be disjoint. Partition the cube into intervals of length at most $2\rho$ per axis for necessity. Endpoint grids attain the packing and piecewise-linear plateaus on the separated boxes implement decoding. Precision of the circuit's own weights is not charged here.

For $1\le d<K$ real inputs, the optimal number of **joint affine regions** of a vector decoder designed for error $\varepsilon$ is of order $\varepsilon^{-(K-d)}$ for fixed $K,d$. Enlarge each image piece to a $d$-plane. Pivot on a maximum absolute minor of its basis. All coefficients on nonpivot coordinates have magnitude at most one by Cramer's rule. At fixed target pivots the sup-norm tube therefore covers relative volume at most $((d+1)\varepsilon)^{K-d}$ in the remaining cube. For the upper bound split the outputs among $d$ chains starting at one prompt apiece. On $[0,1]$ use the tent map $T(x)=2x-4\max(0,x-1/2)$ and output every $a=\lceil\log_2(2/\varepsilon)\rceil$th iterate including the starting value. Each length $2^{-a}$ branch of $T^a$ is onto. Choose the final value exactly and work backwards picking preimages in the desired cells. Rescale to $[-1,1]$. There are at most $2^{a(K-d)}$ joint pieces. The circuit grows with accuracy. A fixed circuit with $d<K$ cannot do this at all accuracies.

## 3. Indexed triples and the price of forgetting labels

For a partition, a labeled triple is marked when exactly two colors occur. All singletons and one universal block are identified. Observe all triples through a fixed anchor. On the other $m=n-1$ vertices observe a supplemental triple system $H$.

**Claim for $n\ge5$.** Full labeled recovery modulo the extreme ambiguity holds exactly when $H$ is connected and its vertex incidence columns are nonzero and distinct. The anchor link graph has an independent set $S$ of the anchor's blockmates complete to the outside, which induces a disjoint union of cliques. Nonempty proper candidate sets are components of the complement. Two disjoint candidates exhausting the vertices give complementary independent sides, distinguished by any mixed triple across that cut. If a remainder exists, each candidate has to be a singleton because the other's outside is a union of cliques and contains the remainder. The link is then complete. The empty candidate can coexist with a nonempty proper candidate only for a complete link. Its possible observed supplements are exactly zero and individual incidence columns. The empty link corresponds to the two extremes. These ambiguities also show necessity.

With $t$ extra triples at most $t$ vertices can have degree one, so $3t\ge2m-t$. For even $m=2t\ge6$ enlarge each edge of a $t$-cycle with its own leaf. For odd $m=2t-1\ge7$ identify the leaves of two nonincident edges. At $m=5$ use 012, 013, 024. At $m=4$ two rows have only three nonzero columns and three rows suffice. This proves the anchored optimum. The unrestricted design problem remains open here.

**Local error theorem.** The minimum, over distinct complete words, of the maximum number of disagreements incident to one vertex is $n-2$ for $n\ge8$. Merging two singletons gives the upper bound. The included script checks $5\le n\le10$ by taking one partition per shape against all labeled words. Joint relabeling preserves vertex loads.

For $n\ge11$, suppose a disagreement has a monochrome side. On $abc$ write the two colorings as $AAB$ and $RRR$. Count remaining points with first color $A,B,$ other and second color $R$ as $u,v,w$, respectively. With second color different from $R$ use $y,x,z$ respectively. From triples with two anchors the loads satisfy $L_a\ge n-2-x+v$ and $L_c\ge1+2(u+v+z)$. Every pair from groups $x,w$ adds one at $a$, settling $w>0$. Otherwise every pair within $x$ or within $y$ adds one in total at $a,c$. Subtracting $2(n-2)$ from their combined load leaves at least
\[
 n-3+v+\binom x2-3x+\binom y2-2y\ge n-12 .
\]
Integrality suffices.

If no disagreement has a monochrome side, any two unequal blocks on opposite sides meet in at most one vertex. Choose a largest noncommon block $R$ of size $r\ge2$. If $r=n$ the words coincide. Write $s_x$ for the opposite block size at $x\in R$. These opposite blocks are disjoint. Each $y\in R\setminus\{x\}$ contributes $n-r-s_x-s_y+2$ distinct disagreements through $x,y$ with third vertex outside all three blocks. The analogous contributions from the opposite block at $x$ are disjoint from these. For $r=2$ we get $n-2$ if both opposite blocks are singletons, else at least $2(n-4)$ at a nonsingleton. For $r=3$ the first sum alone gives $2(n-7)$, improved to $2(n-5)$ if $s_x=1$. Otherwise the combined bound $(r+s_x-2)(n-2r-s_x+2)$ suffices. For $r\ge4$, $2r\le n$, choose minimal $s_x\le n/r$. The first sum gives $(r-2)(n-r-s_x+1)\ge n-2$, checked at $n=2r$ and then by slope. For $2r>n$, any outside vertex disagrees with at least $\binom{r-1}2\ge n-2$ pairs inside.

Consequently up to $e$ flips and $b$ known erasures at **each vertex** permit unique decoding exactly when $2e+b<n-2$. At failure split the singleton-merge star into erased and two flip sets within the bounds. This gives an information threshold, without a running-time claim.

## 4. Where one edge can carry a decision

[mo-515627](https://lefttosolve.com/p/mo-515627) asks for full recovery. Consider the smaller problem of learning the sign of a nonzero scalar near zero from **any** edge of **any** optimal Hamilton cycle, with a fixed decoder and continuous query weights.

Three varying edges suffice. On $K_5$ give the three consecutive edges 01,12,23 weight $t$, the rest zero. For negative $t$ the unique optimum completes the path through vertex 4. For positive $t$ its complement is the unique optimum, since complementation preserves Hamilton cycles on five vertices. See checks.py.

Two varying edges cannot suffice. From either side choose sequences approaching zero with a fixed optimal cycle on each, $A,B$. Any common edge already defeats the decoder. Otherwise both cycles are optimal at zero and form a 4-regular graph. By [Thomason's parity theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf), the number of decompositions is even and the number placing any fixed two edges together is even. Another decomposition therefore exists with the same grouping of the varying edges that belong to the union. Orient its two parts so that $C$ contains exactly the varying edges of $A$. Both new cycles are optimal at zero by additivity, hence $C$ always costs the same as $A$. But $C$ shares an edge with $B$, a contradiction. This argument excludes only the restricted sign gadget, not general adaptive oracle recovery.

