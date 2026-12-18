# A linear lower bound for the binary span of a switching collision

Private paper proof, 16 December 2026. This extends the pair-block argument in [Span.md](../2026-12-16_gnomon-lts-sw-next/Span.md) to a component of arbitrary dimension. It is a necessary condition for a collision, with no claim of unrestricted switching reconstruction.

## Statement

Let $G,H$ be nonisomorphic simple graphs on the same $2k$ vertices with equal edge counts. A binary vector $u$ switches $G$ across its cut, giving $G^u$. Suppose
$$
 f(u)=|\operatorname{Iso}(G,G^u)|-|\operatorname{Iso}(H,G^u)|,\qquad
 \sum_i f(u+e_i)=0\quad\text{for every }u .
$$
In particular $f(0)>0$. Write $U=\operatorname{supp} f$ on the full labeled cube, with complementary masks kept distinct. Join two points of $U$ at Hamming distance two. Let $U_0$ be the connected component containing zero, and put $d=\dim_{\mathbb F_2}\operatorname{span} U_0$.

**Theorem.**
$$
\boxed{\displaystyle d\ \ge\ k+\left\lceil\frac{k-4}{5}\right\rceil .}
$$

The same bound holds for the binary affine dimension of $U$, since $0\in U_0\subseteq U$. In combination with the separate $k+2$ bound of [Span.md](../2026-12-16_gnomon-lts-sw-next/Span.md), this improves the bound on the full span for $k\ge15$. The hypotheses apply to switching-deck collisions and to counterexamples to H2 of the [Lean reduction](../2026-12-16_gnomon-lts-swsubmit/opg-switching-reconstruction-conjecture.R3.H2.R1.lean), since in that case the Walsh spectrum would be concentrated at weight $k$, the zero eigenspace of cube adjacency.

## 1. Actual two-coordinate moves

Restrict $f$ to $U_0$, extending by zero elsewhere. This preserves the cube equation because any two distinct contributing neighbors of a center are at distance two and hence in the same component.

On the coordinate set put an edge $ij$ whenever $u,u+e_i+e_j$ both lie in $U_0$ for some $u$. Call the connected components of this coordinate graph cells. For each cell $D$ the restricted function satisfies the separate equation summing only over $i\in D$, since all contributing indices at any center are in a single cell. Every cell is even. Indeed the Walsh characters diagonalize this separate operator with eigenvalues $|D|-2|S\cap D|$ for character $S$, and the restricted function is nonzero.

The binary span of $U_0$ is exactly the direct sum of the even-weight spaces on its cells. Every move is such an even vector and paths from zero reach all of $U_0$. Conversely the move vectors belong to the span and their sums along coordinate paths give any pair within a cell.

Let $p$ count cells of size two, called pairs. Let the $b$ larger cells have sizes $2a_j$ with $a_j\ge2$, and denote their union by $R$. We have
$$
 k=p+\sum_j a_j,\qquad
 d=k+\ell,\qquad
 \ell=\sum_j(a_j-1),\qquad
 b\le\ell,\qquad k\le p+2\ell .                                    \tag{1}
$$

At every point of $U_0$, the two bits of each pair agree. Switching a whole pair always gives another point in $U_0$ and negates $f$, by the separate two-term equation centered one flip away. In signs $x_i=(-1)^{u_i}$, this means the support is a product of the entire pair sign cube and a set $Y\subseteq\{\pm1\}^R$ of residual signs. It contains $(\mathbf1,\mathbf1)$.

One real dimension estimate is central. If $w\in\mathbb R^R$ is orthogonal to every $y\in Y$, subtracting the identities at the two ends of a move within $R$ gives $w_i y_i+w_j y_j=0$. On each larger cell the values of $w$ are therefore determined by any one of them, using a fixed witnessing move on each edge of a spanning tree. In particular
$$
 \dim_{\mathbb R}\bigl(\operatorname{span}_{\mathbb R}Y\bigr)^\perp\le b.       \tag{2}
$$

It suffices to prove $p\le3b+4$. We may assume $p\ge3$.

## 2. Signed pair action and the residual columns

Write $A$ for the signed adjacency matrix of $G$, with zero diagonal, $+1$ for an edge and $-1$ for a nonedge. Label the two entries of pair $i$ by $a=0,1$. For every fixed $y\in Y$ the edge count is constant on all sign choices $s\in\{\pm1\}^p$ of the pairs. In the sum of switched signs over unordered vertex pairs this forces every coefficient of $s_i s_j$ and of $s_i$ to vanish. Thus the $2\times2$ blocks between pairs are balanced. They have exactly the following forms, with one indicated coefficient $\pm1$ and the other two zero:
$$
 C_{ij}(-1)^a,\qquad C_{ji}(-1)^{a'},\qquad B_{ij}(-1)^{a+a'}.
$$
Here $a'$ is the entry label in pair $j$, $B$ is symmetric and $C,B$ have zero diagonals. The linear coefficients give
$$
 F_{ti}=A_{t,(i,0)}+A_{t,(i,1)}\quad(t\in R),\qquad F^\top y=0\quad(y\in Y).
$$
Consequently $\operatorname{rank}F\le b$ by (2).

Consider the group of signed coordinate permutations acting on switch signs by $x\mapsto \phi(\lambda x)$, with coordinatewise signs $\lambda$, satisfying
$$
 A_{\phi(i),\phi(j)}=\lambda_i\lambda_j A_{ij}.
$$
Such an action preserves the isomorphism type of each switched graph, hence also $f$. Restrict to the subgroup preserving $U_0$ and the slice with residual signs $\mathbf1$. The underlying permutation preserves the coordinate cells, since it preserves actual moves. It permutes the pairs by a permutation $\pi$ and acts on $R$ by an ordinary permutation $\rho$ on this slice. Its signs are one common $q_i$ in each pair and $+1$ on $R$. Write the sign of its within-pair permutation as $\mu_i q_i$.

The action on $s$ is transitive on each parity class. Indeed for two points of the slice of equal pair parity, the switched graphs have the same type by the pair negation rule. Any isomorphism between them induces such a signed permutation by undoing the switches, explicitly $\lambda_i=x_i x'_{\phi(i)}$. It maps the component to itself since the two points lie in it. The linear part therefore preserves the pair partition and the residual set, so this permutation preserves the slice. Also $\prod_i q_i=1$ for every group element, because it preserves the sign of $f$.

Let $M e_i=\mu_i e_{\pi(i)}$ and $N e_i=q_i e_{\pi(i)}$. Substitution into the signed blocks gives
$$
 M^\top C N=C,\qquad M^\top B M=B,\qquad F_{\rho(t),\pi(i)}=q_i F_{ti}.      \tag{3}
$$
Write $\Gamma$ for the finite image consisting of the pairs of signed matrices $(M,N)$, and $P$ for its image on pair permutations $\pi$.

Every symmetric matrix invariant under conjugation by $N$ is diagonal. Its quadratic form on the sign cube depends only on parity, hence is a linear combination of the constant and full characters. The quadratic cross coefficients vanish since $p\ge3$. The diagonal is constant on the $P$-orbits. This applies to $F^\top F$, so the nonzero columns of $F$ are orthogonal.

Let $Z$ be the indices of zero columns of $C$, and $z=|Z|$. If $i\in Z$ then $F_{\cdot i}\ne0$. Otherwise the two vertices of the pair would have opposite external rows everywhere by the three block forms and the definition of $F$. Swapping those vertices realizes their joint switch while fixing all other vertices, contradicting the change of sign of $f$. It follows that
$$
 z\le\operatorname{rank} F\le b .                                    \tag{4}
$$

## 3. The cost of pair permutations

For a row orbit $O$ of $P$ let $m=|O|$, let $C_O$ denote those rows with all columns, and put $c_O=\operatorname{rank} C_O$. By (3), $C_O^\top C_O$ is invariant under $N$ and hence diagonal. In particular $c_O$ counts the nonzero columns in $C_O$ and
$$
 \sum_O c_O\ \ge\ p-z .                                               \tag{5}
$$

If a column orbit $J$ meets the nonzero columns of $C_O$, every column in $J$ is nonzero there, so $|J|\le m$. If $|J|=m$, the square block $D=C_{O,J}$ is invertible. Then $D^\top B_{O,O}D$ is symmetric and invariant under $N$ restricted to $J$. Extending by zero outside $J$ shows it is diagonal and scalar on $J$. Since $D^\top D$ is also scalar on $J$ and positive definite, $B_{O,O}$ is scalar on $O$, hence zero by its diagonal. This is the invariant-matrix argument of [Span.md](../2026-12-16_gnomon-lts-sw-next/Span.md) applied to one block.

Order the orbits by nondecreasing size. Successively fix all earlier orbits pointwise in $P$ and take the image of that pointwise stabilizer on the current orbit $O$. Denote this image by $P_O^*$. The orders of the successive images multiply to $|P|$. We claim
$$
 \nu_2(|P_O^*|)\le m-c_O/2.                                            \tag{6}
$$

For $m=1$ this is immediate. For $c_O=0$ use $\nu_2(m!)\le m-1$. If $C_{O,O}\ne0$, the equal-size argument gives $B_{O,O}=0$. Thus the orientation $i\to j$ for $C_{ij}\ne0$ on $O$ is a tournament preserved by $P_O^*$. A tournament admits no automorphism of order two, since a transposed pair would reverse its arrow. The group has odd order by Cauchy's theorem.

In the remaining case $m>1$, $c_O>0$ and $C_{O,O}=0$, the off-diagonal entries of $B_{O,O}$ are all signs. By the equal-size argument, every active column of $C_O$ lies in a strictly smaller orbit. Hence all these columns are fixed as indices by the pointwise stabilizer of the earlier orbits.

Every row of $C_O$ is nonzero by transitivity. Group these rows into $h$ projective classes, meaning equality up to a sign. They all have the same size $s=m/h$, because (3) preserves this equivalence and $P$ is transitive on $O$. Also $h\ge c_O$.

The action of $P_O^*$ on the $h$ classes is elementary abelian of exponent at most two. Indeed for a lift to (3), all active column indices are fixed, so the projective row at $\pi(i)$ is the projective row at $i$ multiplied by the same coordinate signs $(q_j)_j$. Hence every induced permutation of row classes is the restriction of a coordinate sign change. Such permutations commute and square to the identity, irrespective of the choice of lifts.

An elementary abelian permutation group on $h$ points has order at most $2^{h/2}$. On any orbit of size $2^a$ the image is regular since it is transitive and abelian, and $a\le2^a/2$. The group embeds in the product of the images on its orbits. The kernel fixing all row classes in $P_O^*$ lies in a product of $h$ copies of $S_s$. Thus
$$
 \nu_2(|P_O^*|)\le h/2+h(s-1)=m-h/2\le m-c_O/2,
$$
proving (6). Summing and using (5) gives
$$
 \boxed{\displaystyle \nu_2(|P|)\le(p+z)/2.}                          \tag{7}
$$

## 4. The cost of the signs

The orbit of the all-positive vector under $N$ has size $2^{p-1}$. Thus $\nu_2(|\Gamma|)\ge p-1$.

Build the constraint graph on vertices $M_i,Q_i$, one of each for each pair. Join $M_i$ to $Q_j$ when $C_{ij}\ne0$ and $M_i$ to $M_j$ when $B_{ij}\ne0$. In the kernel of $\Gamma\to P$, (3) forces the signs $\mu_i,q_i$ to be constant on each connected component.

Suppose first $z>0$. The $z$ isolated $Q$ vertices are exactly those indexed by $Z$. All $M_i$ for $i\in Z$ lie in a single component $D$, because their mutual blocks must be checkerboards. If $M_j$ is outside $D$, then for $i\in Z$ the only possible block between $i,j$ is $C_{ij}\ne0$. Indeed $C_{ji}=0$ and $B_{ij}$ would connect the components. Hence $Q_j$ lies in $D$. For any two $M$ vertices outside $D$, their $Q$ vertices are in $D$, so neither arrow is possible between their indices. They are joined by a checkerboard edge. Thus there are at most two components containing $M$ vertices.

Among all assignments constant on these components and the isolated $Q$ vertices, the condition $\prod_i q_i=1$ removes one binary freedom, because there is an isolated $Q$ vertex. This bounds the order of the actual kernel by $2^{z+1}$. Combining with (7),
$$
 p-1\le (p+z)/2+z+1,\qquad p\le 3z+4.                               \tag{8}
$$

If $z=0$, $C$ is invertible by its orthogonal columns. For any $P$-orbit $O$ the coordinate projection $E_O$ belongs to the space of invariant symmetric matrices for $M$. Congruence $T\mapsto C^\top T C$ injects this space into the invariant symmetric matrices for $N$, which are exactly the diagonal orbit-constant matrices. The latter space is already spanned by the $E_O$. Hence $B$ is diagonal, and thus zero. The whole permutation group $P$ preserves a tournament and has odd order.

There are at most three components of the sign constraint graph in this case. Each contains an $M$ vertex. Select one representative $M_i$ from each. For every two representatives one arrow is present, so the $Q$ vertex of one belongs to the component of the other. A given representative's $Q$ vertex can account for at most one such pair, as the representatives have distinct components. For $c$ components this gives $\binom c2\le c$. The sign kernel therefore has order at most $2^3$, which gives $p-1\le3$ and again $p\le3z+4$.

Finally (1), (4) and (8) give
$$
 k\le p+2\ell\le 3b+4+2\ell\le5\ell+4 .
$$
Since $d=k+\ell$, this proves the theorem. The argument bounds the affine dimension and does not by itself bound the support by $2^d$ from below.
