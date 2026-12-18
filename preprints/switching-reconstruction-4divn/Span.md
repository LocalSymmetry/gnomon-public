# Switching reconstruction requires large binary span

**Status.** Written proof for independent review. No proof here purports to eliminate the whole larger-support case. The statement is unconditional, with no dependence on the earlier proposed extremal proof. Section 3 uses the independent reviewer's shorter invariant-matrix argument.

## 1. Setting and result

Take $n=2k$, with $k$ even and $k\ge4$. For a graph $G$ use its signed matrix $Q$ with zero diagonal and signs $+1$ for edges and $-1$ for nonedges. Identify a binary switch mask $u\in\mathbb F_2^n$ with the sign vector $x_i=(-1)^{u_i}$. Switching to $G^u$ multiplies entry $Q_{ij}$ by $x_i x_j$. We keep the **full labeled cube** throughout, so complementary masks are distinct points giving the same graph.

Let $G,H$ be nonisomorphic simple graphs on this vertex set, with the same degree multiset. Set
$$
 f(u)=\#\mathrm{Iso}(G,G^u)-\#\mathrm{Iso}(H,G^u),\qquad
 U=\{u:f(u)\ne0\},\qquad L=\mathrm{span}_{\mathbb F_2}(U).
$$
Thus $0\in U$. On the two graph types the values are $a=|\mathrm{Aut}(G)|$ and $-b=-|\mathrm{Aut}(H)|$. Suppose
$$
 Af(u)=\sum_{i=1}^n f(u+e_i)=0\qquad\text{for every }u.
 \tag{1}
$$
This holds for a switching-deck collision by transferring a vertex flip across each isomorphism. It also holds for any counterexample to the larger-support hypothesis H2 of the submitted reduction, because on a Walsh character indexed by $S$ the eigenvalue of $A$ is $n-2|S|$, and every off-middle moment would vanish.

Partition the coordinates into cells by
$$
 i\sim j\quad\Longleftrightarrow\quad e_i+e_j\in L.
 \tag{2}
$$

**Theorem.** Every cell has even size and the number $c$ of cells satisfies $c\le k-2$. In particular
$$
 \boxed{\dim_{\mathbb F_2}L\ge k+2.}
$$
Indeed the vectors $e_i+e_j$ within cells span a direct sum of even-weight spaces of total dimension $n-c$. The same bound holds for the affine dimension of $U$ because $0\in U$. If one passes to the quotient by the all-ones mask, the lower bound there is $k+1$, since $U$ contains the all-ones mask. No such quotient is used in the argument.

## 2. Legal coordinate masks and invariance

At each center $v$, if $f(v+e_i)$ and $f(v+e_j)$ are both nonzero, then $e_i+e_j\in L$. Thus no cancellation in (1) can cross the cells of (2). Every cell $D$ gives a legal separate equation
$$
 A_D f(v):=\sum_{i\in D}f(v+e_i)=0.
 \tag{3}
$$
In other words, multiplying the summands by a cell indicator is justified by the support of the original equation. It does not assume that a marked vertex is supplied by the deck. The Walsh eigenvalues of $A_D$ are $|D|-2|S\cap D|$. As $f\ne0$, each cell is even, and
$$
 f(u+\mathbf 1_D)=(-1)^{|D|/2} f(u).
 \tag{4}
$$
In particular a two-cell exchanges the two graph types, and if one exists then $a=b$.

Every mask in $U$ has even weight. Indeed switching a set of size $t$ changes the number of edges by $t(n-t)$ modulo two. Both graph types have the same number of edges, and $n$ is even.

Every graph isomorphism $\phi:G^u\to G^v$ for $u,v\in U$ induces the affine action
$$
 w\longmapsto \phi(w+u)+v
 \tag{5}
$$
on the full cube. This action preserves $f$ pointwise in the sense that the values at a point and its image agree, since the same vertex permutation is an isomorphism between the corresponding switched graphs. It maps $U$ onto $U$ and its linear part preserves $L$, because $L$ is also the space spanned by pairwise differences in $U$. Consequently $\phi$ permutes the cells of (2).

## 3. A matching obstruction

We first record a graph lemma that does not require the matching subcube to exhaust $U$.

**Lemma.** Suppose the vertices are partitioned into $k$ pairs. Switch the two vertices of pair $i$ together using a sign $z_i=\pm1$. Suppose the resulting graphs have two distinct isomorphism types according to $\prod_i z_i$, both with the same number of edges. Assume that any two choices of the same parity are related by some graph isomorphism preserving the partition into pairs. This is impossible for even $k\ge4$.

**Proof.** Work in the initial graph at $z=\mathbf1$. The sum of signed entries over unordered vertex pairs is constant over all $z$. Its coefficient at $z_i z_j$ is the sum of the four entries between pairs $i,j$. Thus each such $2\times2$ block has two positive and two negative entries.

Order each pair by labels $r=0,1$. Use matrices $C,B$ of order $k$ with zero diagonal, $B$ symmetric. The block from pair $i$ to pair $j$ has exactly one of the following forms, with coefficient $\pm1$ and other coefficients zero:
$$
 C_{ij}(-1)^r,\qquad C_{ji}(-1)^s,\qquad B_{ij}(-1)^{r+s},
$$
where $r,s$ denote row and column labels. Let $d_i$ be the internal sign. If column $j$ of $C$ is zero, the two vertices in pair $j$ have opposite rows outside that pair. Swapping them realizes the cut of that pair and identifies the two graph types, a contradiction.

Consider triples $(p,\mu,q)$ satisfying
$$
 d_{p(i)}=d_i,\quad
 C_{p(i),p(j)}=\mu_i q_j C_{ij},\quad
 B_{p(i),p(j)}=\mu_i\mu_j B_{ij}.
 \tag{6}
$$
Here $p$ permutes pairs and $\mu,q$ are sign vectors. These are precisely the pair-preserving isomorphisms from the cut $q$ to the initial graph, with within-pair permutation sign $\mu_i q_i$ at pair $i$. This follows by direct substitution in each block. Write $M e_i=\mu_i e_{p(i)}$ and $N e_i=q_i e_{p(i)}$ using real basis vectors. Thus $M^\top C N=C$ and $M^\top B M=B$. The triples form a group by composition of these signed permutations, retaining both global choices $(\mu,q)$ and $(-\mu,-q)$. The action on switch signs is $z\mapsto Nz$. It is transitive on each parity class, since for any isomorphism from $z$ to $z'$ preserving pairs one can undo the target switch to obtain (6) with $q_i=z_i z'_{p(i)}$.

Let $\mathcal T$ be the space of real symmetric matrices satisfying $M^\top T M=T$ for every triple. Let $\mathcal D$ be the space of diagonal matrices constant on the orbits of the underlying pair permutations $p$. Then $\mathcal D\subseteq\mathcal T$. For every $T\in\mathcal T$ the symmetric matrix $C^\top T C$ is invariant under $N$. In particular the quadratic form
$$
 z^\top C^\top T C z
$$
depends only on $\prod_i z_i$ on the full sign cube. The corresponding function is a linear combination of the constant and the full character. Since $k\ge4$, all degree-two coefficients vanish and $C^\top T C$ is diagonal. Its diagonal is constant on the $p$-orbits. Taking $T=I$ gives diagonal $C^\top C$ with positive diagonal, since no column is zero. Hence $C$ is invertible.

It follows that $T\mapsto C^\top T C$ injects $\mathcal T$ into $\mathcal D$. The reverse inclusion gives $\mathcal T=\mathcal D$. Both $B$ and $CC^\top$ belong to $\mathcal T$, so $B=0$ and $CC^\top$ is diagonal.

Draw $i\to j$ for $C_{ij}\ne0$. This gives a tournament. The diagonal entries of $CC^\top$ are the outdegrees $r_i$, and those of $C^\top C$ are the indegrees $k-1-r_i$. By $(CC^\top) C=C(C^\top C)$, every arrow $i\to j$ forces $r_i+r_j=k-1$. Since every pair has one arrow and $k\ge3$, all outdegrees coincide. This is impossible because $k-1$ is odd. $\square$

## 4. All cells have size two

By (4), the switches of whole cells form a matching subcube whose graph types alternate with the number of switched pairs. The cells are preserved as a partition by (5), so Section 3 applies. Hence $c=k$ is impossible, even if other support points exist.

## 5. One cell of size four

If $c=k-1$, there is one four-cell $D$ and $p=k-2\ge2$ two-cells. Work on the slice where the bits on each two-cell agree. It contains zero. Denote by $s\in\{\pm1\}^p$ the signs on these pairs and by $y\in\{\pm1\}^4$ the remaining signs. By (4),
$$
 f(s,y)=a\left(\prod_i s_i\right)g(y),
 \qquad g(y)\in\{0,1,-1\},\qquad g(\mathbf1)=1.
$$
Here $g(-y)=g(y)$, and its support has even bit parity. On this slice $A_D f=0$ gives the four-cube equation for $g$. Each odd vertex of the four-cube has one neighbor in each of the four antipodal pairs of even vertices. Hence the four values of $g$ on the antipodal pairs sum to zero. Either two pairs or four pairs are active.

### Two active antipodal pairs

The supported signs in $D$ correspond in bit notation to $0,\mathbf1_D,w,w+\mathbf1_D$ for a weight-two vector $w$. These are exactly all unions of the two pairs determined by $w$ and its complement. Their signs alternate with the number of pairs switched. On the entire slice, the support is now a matching subcube.

Any isomorphism between its points preserves $D$ and the original two-cells as a partition by (5). Its affine action preserves the chosen slice, since the endpoints lie there and the linear part permutes the original two-cells. Thus it preserves the slice support as a set. This support is linear in bit notation, so the linear part also preserves it. Its weight-two elements are the refined matching pairs. Section 3 gives a contradiction.

### Four active antipodal pairs

Every even $y$ occurs with every $s$. The even sign vectors in four dimensions span $\mathbb R^4$, as seen from the four mutually orthogonal rows
$$
 (1,1,1,1),\quad(1,1,-1,-1),\quad(1,-1,1,-1),\quad(1,-1,-1,1).
$$
For any fixed $y$ the total number of edges is independent of $s$. The $s_i s_j$ coefficients give balanced pair blocks $C,B$ as in Section 3. The $s_i$ coefficient is the dot product of $y$ with the sum of the two rows from pair $i$ into $D$. Hence those two rows are opposite. Denote their first rows by the rows of the $p\times4$ sign matrix $R$.

Again $C$ has no zero column. Otherwise the corresponding pair has opposite external rows on all vertices, realizing its switch by a transposition. Now use equality of degree multisets. For any cut vector $x$ its signed degree vector is $\operatorname{diag}(x)Q x$, so $\|Qx\|^2$ is constant on the support. On the chosen slice the two entries of $Qx$ at pair $i$ are
$$
 d_i s_i \ \pm\ \big(2(Cs)_i+(Ry)_i\big).
$$
The four entries on $D$ do not depend on $s$, because the two external rows from each pair are opposite. It follows that $\|2Cs+Ry\|^2$ is independent of $s$ for each even $y$. The quadratic and linear Walsh coefficients in $s$ yield
$$
 C^\top C\ \text{diagonal},\qquad C^\top R y=0\quad\text{for every even }y.
$$
The first conclusion and the nonzero columns make $C$ invertible. The second forces $R=0$, contradicting that its entries are signs.

This eliminates $c=k-1$ and completes the proof. $\square$
