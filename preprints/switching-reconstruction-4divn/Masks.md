# Legal multipliers and a component-wise bound

**Status.** Written corollary of [Main.md](Main.md). The exact linear-algebra distinction below is independent of that bound.

## 1. What a free extra mask would do

Let $A$ be cube adjacency on the full labeled binary cube, $n=2k$, over the rationals. Its nullspace is the middle Walsh layer. For any coordinate $i$, let $M_i$ be multiplication by the binary mask $u_i=(1-\chi_{\{i\}}(u))/2$. Then
$$
 \ker A\ \cap\ \ker(A M_i)=0.
$$
Indeed for $Af=0$, the masked observation is $-A(\chi_{\{i\}}f)/2$. Multiplication by that character moves every middle frequency to weight $k-1$ or $k+1$, on which adjacency is invertible. Since the original kernel is nonzero, one free binary multiplier is optimal. In the support-deficit formula this explicitly realizes zero deficiency: on every $S$ the map $A M_i$ injects the ambiguity supported on $S$ into the span of the $S$ columns of $A$.

For an unmarked graph deck a free coordinate mask is not supplied. We distinguish the linear benchmark from what can be recovered directly.

## 2. Which masks are available by row rescaling

Let $D$ be any candidate support. Join $u,v\in D$ when their Hamming distance is two. A multiplier $h$ can be implemented for all vectors $g$ supported on $D$ by an identity
$$
 A(hg)(w)=b(w)Ag(w)
$$
with a scalar $b(w)$ determined by the row, exactly when $h$ is constant on each connected component of that distance-two graph. To see necessity, test individual point masses at any two possible neighbors of the row. Sufficiency follows because all neighbors of a row lying in $D$ are mutually at distance two.

Thus these masks alone never increase the rank on $D$. They **do** split every candidate kernel vector into independent component-supported kernel vectors. For a character mask $\chi_T$ one also has
$$
 A(\chi_T g)=\chi_T(Ag-2A_Tg).
$$
It follows that all unions of coordinate cells in Section 2 of [Span.md](Span.md) are available character masks and yield the separate equations there. The proof uses the algebraic support of possible switches. It never treats a card as containing a marked switched vertex.

## 3. Every surviving support component is large

Take the actual support $U=X\cup Y$ of a putative collision. For a nonempty connected component $W$ of the distance-two graph on $U$, define $f_W=\mathbf1_W f$. Then $A f_W=0$. Both graph types occur in $W$ by the zero total. Furthermore every isomorphism between two switches of the same type in $W$ acts by (5) of Span.md on the full cube. It preserves $U$, preserves Hamming distance, and sends a point in $W$ to a point in $W$. It therefore preserves $W$ and $f_W$.

Consequently the hypotheses used in the proof of Main.md hold for $f_W$ after translating a point of $W$ to the origin. More explicitly, the proof needs the two constant nonzero amplitudes, the graph type and degree data at the supported masks, the kernel equation, and preservation of the function by the induced affine maps between equal-type supported masks. Outside $W$ one need not exclude the same graph types, because the proof only compares graph types at supported masks. Where a symmetry group is used, take the subgroup preserving $W$ in addition to the indicated slice and coordinate partitions. The required transitivity still follows from the preceding endpoint argument. The orbit-size identity in Section 4 of Main.md is global and is not used to prove the bound. Thus
$$
 |W|\ge 2^{k+1}
$$
with strict inequality for unequal automorphism orders. In particular support smaller than $2^{k+2}$ must be connected under two-bit moves.

This supplies a test without guessing the other graph. Construct a set $D$ of cuts of the known graph $G$ by requiring the degree multiset and any other independently recoverable graph statistics to agree with $G$. If the component of zero in the distance-two graph on $D$ has fewer than $2^{k+1}$ labeled masks, no rival can exist. One can start at zero and generate only two-bit moves, checking each proposed cut against the chosen statistics. This can certify individual graphs but carries no polynomial-time guarantee.

## 4. Additional direct tests from the deck

For any simple pattern $F$ on at most $n$ vertices with $h$ odd-degree vertices, let
$$
 I_F(Q)=\sum_{\phi:V(F)\hookrightarrow V(G)}\ \prod_{ij\in E(F)}Q_{\phi(i),\phi(j)}.
$$
Under a switch each product changes exactly by the sign character on the images of the odd-degree vertices. Hence the observations on the unmarked deck satisfy
$$
 \sum_{v\in V(G)} I_F(Q^{\{v\}})=(n-2h)I_F(Q).
$$
Whenever $h\ne k$, this recovers the original statistic and it may be included in $D$. The pattern can use all vertices. For a lighter test, the list of scalar values $\mathbf1^\top Q^r\mathbf1$ for fixed exponents $r$ is also recoverable when $n>4$. As a function of cut signs $x$ each value is $x^\top Q^r x$. Its diagonal part is $\mathrm{tr}(Q^r)$, the same on every card by diagonal conjugation, and its off-diagonal part has adjacency eigenvalue $n-4$.
