# Realizability on two disjoint paths

Consider all labeled copies of $P_p\sqcup P_q$ on a fixed vertex set, $2\le p\le q$. A real weight on the copies is invisible if its total is zero on the completions of every labeled one-edge deletion. Call it **realizable by two orbits** when a group of vertex permutations preserves the weight and acts transitively on each sign separately.

**Theorem.** A nonzero invisible weight realizable by two orbits exists exactly for $p=q=4$. In contrast, the full linear kernel has dimension 11 on $P_4\sqcup P_8$ and dimension 315 on $P_4\sqcup P_5$. These calculations distinguish the signed linear obstruction from its realization by symmetry. They do not give uncolored reconstruction counterexamples.

## 1. Lengths and signs

The [single-tree calculation](Trees.md) on a smallest component forces $p=4$ and the path sign on that component. At $q=4$ the product of two alternating signs on any fixed partition works. The subgroup preserving both parts and having total even sign is transitive on each sign of that product.

For $q>4$ let $u$ be the order on the long path with vertex set $T$, and $v$ the order on the short path with set $R$. Fix a total order on the labels and use $\epsilon(u,v)$ for the sign of the concatenation. Write
$$
f(u,v)=\epsilon(u,v)g_T(u).
$$
The dependence on $v$ is exhausted by the alternating sign. A vertex permutation $\pi$ preserving $f$ satisfies
$g_{\pi T}(\pi u)=\operatorname{sgn}(\pi)g_T(u)$.
Every active order $u$ occurs with either sign by varying $v$. Thus sign transitivity implies transitivity on active long-path orders modulo reversal, including under the setwise stabilizer of $T$ when $T$ is fixed.

For $q\ge7$, cuts after one and two vertices of the long path cannot exchange a fragment with the short path. The path proof forces $q$ even and the alternating sign on the long path. In particular $q$ must be divisible by four since reversal preserves the graph. For $q\ge16$ divisible by four, cutting after eight gives four restorations with equal signs and no exchange with a four-vertex path. This forces zero. We treat the remaining lengths below.

## 2. Eight and twelve vertices in the long path

Now $g_T$ is a constant $c(R)$ depending only on the four-set $R$. When $q=12$, cutting after four gives a path of order eight and two of order four. Reattach either four to the eight. Each choice has four orientations, all with the same permutation sign since every block length is a multiple of four. Therefore $c(R)+c(S)=0$ for every pair of disjoint four-sets. Three mutually disjoint four-sets force zero.

For $q=8$ the corresponding equations are exactly
$$
c(R)+c(S)+c(U)=0 \qquad (R,S,U\text{ partition the twelve labels into fours}).
$$
The other cuts cancel by rotation or by reversing a piece of order two or three. Conversely every such $c$ gives an invisible function.

These equations say precisely that $c(R)=\sum_{x\in R}a_x$ with $\sum_x a_x=0$. For distinct $x,y$, the difference $c(P+x)-c(P+y)$ is independent of the three-set $P$ avoiding them. Compare the two partitions exchanging $x,y$ between disjoint three-sets and use a common disjoint three-set for overlapping ones. These differences satisfy the additive cocycle identity by using the same $P$ for three points. Thus they are differences of point weights. The remaining additive constant is absorbed by adding the same amount to every point weight, and the partition equation gives sum zero. The weight vector is unique. This proves the dimension 11.

Suppose a group realizes a nonzero solution. Every member fixing an active $R$ setwise is even since $c(R)\ne0$, and hence preserves the vector $a$ by uniqueness. Transitivity on each sign forces $a$ constant separately on $R$ and its complement. Indeed all choices of the two path endpoints on either side are possible at a fixed sign, adjusting the order of interior vertices to correct parity. The unordered pair of endpoint weights on that side must always agree. At least two different four-sets are active by the partition equation. Their complements overlap and each four-set has a point outside the other. These two constancy partitions force one constant everywhere, necessarily zero.

## 3. Five vertices in the long path

Deleting an end of $u$ gives two four-paths and an isolated label $x$. For any order $z$ of $T\setminus\{x\}$ the sum
$$
g_T(xz)+g_T(zx)=h_T(x)
$$
is independent of $z$. Indeed the two terms from the other four-path depend only on its own order and the total must vanish after division by a common permutation sign. The four-block swap and the cyclic shift on five letters are even. We obtain $h_T(x)=-h_{R\cup\{x\}}(x)$. Rotating five times solves the equations uniquely,
$$
2g_T(u)=h_T(u_1)-h_T(u_2)+h_T(u_3)-h_T(u_4)+h_T(u_5).
$$
Reversal is consistent. Cutting after two creates orders two and three, with no cross transfer. The four signed concatenations cancel because reversing either piece is odd and the formula is additive across the two pieces. Thus any assignment to the opposite pairs of $h$ entries works. There are $\binom94 5/2=315$ free entries.

For an active $u$, the three entries of $h_T$ on odd positions must coincide under sign transitivity. Permuting these three positions leaves $g_T$ unchanged and nonzero. Choose the short order to give each resulting graph the same sign. A group member carrying one to another must preserve the $h_T$ values up to overall permutation sign, by their definition. That sign is positive since $g_T$ is unchanged and reversal preserves $g_T$. Hence the ordered triple of odd-position values can change only by reversal. If unequal it has at least three permutations, impossible.

Consequently each active $T$ has either constant nonzero $h_T$ or four equal nonzero entries and one zero. To see this write $a,a,a,b,c$ for the five values from an active word with common odd value $a$. Every mixed triple in odd positions must give zero. If only $b$ differs from $a$, using $a,a,b$ forces $b=0$. If both differ, using $a,a,b$ and $a,a,c$ forces $b=c$ and $a=0$, then $a,b,b$ forces $b=0$ too.

All active sets are equivalent under the group. If the first case holds, adjacent four-sets $R,S$ under disjointness must have opposite constants on their complementary five-sets. Starting from an active $R$, take cyclic intervals of length four in an ordering of the nine points with $R$ first. Stepping by four gives an odd cycle of disjoint neighbors through $R$, impossible.

In the second case write $z$ for the unique zero in $T$. The active long orders have $z$ second or fourth, with the same nonzero $g_T$. The stabilizer of $T$ fixes $z$, is even, and acts transitively on the positive graphs at this partition. There are $24\cdot12/2=144$ of them. Inside the group of permutations of the two remaining fours with total sign even, of order 288, the stabilizer has index at most two. It contains the alternating group on each four separately since every 3-cycle lies in any subgroup of index at most two. For any $x\in T\setminus\{z\}$ the set $T\setminus\{x\}$ is also an active **short** set by the nonzero opposite entry. Its alternating group fixes the complement pointwise, preserves $T$ and can move $z$. This contradicts uniqueness of the zero.

## 4. Six vertices in the long path

Here the normalized function $g=g_T$ is invariant under cyclic rotation, by the end cut, and negated by reversal of six vertices. Cutting after two gives an edge $ab$ and two four-paths. For a four-word $w$ the four ways to rejoin the edge to $w$ contribute, after factoring out the common sign,
$$
g(abw)-g(baw)+g(abw^{\rm rev})-g(baw^{\rm rev})=2(g(abw)-g(baw)).
$$
The other side depends only on the other four-path. Hence $D(a,b)=g(abw)-g(baw)$ is independent of the order of the remaining four letters. By cyclic invariance this gives every adjacent exchange difference. $D$ is skew and has zero row sums, by moving a letter cyclically through the other five. We have
$$
2g(w)=\sum_{i<j}D(w_i,w_j),
$$
since the two sides have the same adjacent differences and both negate under reversal.

Under sign transitivity we may normalize all nonzero $g$ values to $\pm1$ since both signs occur over any active long order. Thus all $D$ entries are in $\{-2,-1,0,1,2\}$. Every active cyclic order admits rotation by two preserving $D$. Indeed all six cyclic shifts can occur at the same sign of $f$ by choosing the short path order. Within the dihedral permutations of those six labels, the image of the partition stabilizer therefore has size at least six. It has index at most two in the dihedral group of order twelve and contains the rotation of order three. This element acts trivially on $D$, since that action can only be by an overall sign.

This leaves a small exhaustive check in [sixpath.py](sixpath.py). Normalize one active order to $0,1,2,3,4,5$ with $g=1$. Rotation by two gives one skew parameter in each parity triple and three across them. The three cross parameters sum to zero. Of 475 choices, 32 give the required first value, three have all 720 values in the allowed set, and none preserve rotation by two on every active word. This only uses necessary conditions, so no other cut equation is needed. See [sixpath.log](sixpath.log).

This completes the proof for two paths. The distinction between vertex-group actions and arbitrary permutations of the list of graphs is essential.
