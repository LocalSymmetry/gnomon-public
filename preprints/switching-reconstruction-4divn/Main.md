# A switching collision needs twice the minimum cube support

**Status.** Written synthesis for independent review. Formal verification currently covers the upstream Walsh reduction, not this statement.

Let $n=2k$ be divisible by four, with $k\ge4$. Let $G,H$ be nonisomorphic simple graphs with the same degree multiset. On the full labeled binary cube put
$$
 f(u)=\#\mathrm{Iso}(G,G^u)-\#\mathrm{Iso}(H,G^u).
$$
Suppose $\sum_i f(u+e_i)=0$ identically. Write $X,Y$ for the positive and negative supports, $U=X\cup Y$ and $M=2^k$. Then the proposed bound is
$$
 \boxed{|U|\ge2M.}
$$
In fact equality is possible only if $|\mathrm{Aut}(G)|=|\mathrm{Aut}(H)|$. This does not rule out equality or larger support for equal automorphism orders.

## 1. Normalization and the Walsh fibers

Divide $f$ by the common greatest divisor of the two automorphism orders, giving $g=A\mathbf1_X-B\mathbf1_Y$ with positive coprime integers $A,B$. The cube equation implies only middle Walsh coefficients may be nonzero, so the total of $g$ is zero. In particular $A|X|=B|Y|$ and both supports are nonempty.

For each nonzero Walsh coefficient indexed by a $k$-set $S$, the signed sums over the $M$ fibers of the coordinates in $S$ have alternating signs and equal nonzero magnitude. Indeed summing over the other coordinates kills all characters except those supported on $S$, and the only surviving character is that of $S$ itself. Match positive-total and negative-total fibers arbitrarily in pairs. Each pair has total zero, so its counts of $X,Y$ points are positive multiples of $(B,A)$ with a common multiplier. Hence
$$
 |U|\ge \tfrac M2(A+B).
 \tag{1}
$$

The Walsh expansion also gives a multilinear polynomial of degree at most $k$ in the binary bits by replacing each sign by $1-2u_i$. Its coefficients are integers, by inclusion-exclusion on the values at binary points. Thus it may be reduced modulo two.

## 2. Unequal automorphism orders

Suppose $|U|\le2M$. If the two orders differ, (1) shows the ratio is either two or three up to inversion. Exchange signs and translate the cube to a point of the larger-amplitude support if needed, so $B=1$ and $A=2$ or $3$. Translation preserves the cube equation.

For $A=2$, reducing $g$ modulo two gives $\mathbf1_Y$. Its weight is $2|U|/3\le4M/3$. The elementary gap argument of Section 1 of [BinaryClassification.md](BinaryClassification.md) gives $|Y|=M$ and $Y$ is an affine $k$-flat. Translate it to a linear space and quotient the binary cube by this space. At a point $z$ the number of neighbors in $Y$ is the multiplicity of the quotient label of $z$ among the $2k$ coordinate images. The kernel equation makes every such multiplicity even, being twice the number of neighbors in $X$. These images span the $k$-dimensional quotient. There are therefore exactly $k$ distinct images, a basis each repeated twice. A point has a neighbor in $X$ exactly when its quotient label has weight one in that basis. For any $x\in X$, all neighbors of $x$ have this property. The nonzero label $w$ of $x$ must thus satisfy $|w+e_j|=1$ for every basis direction, impossible for $k>2$.

For $A=3$, equality holds in (1). Each matched pair of fibers contains exactly one positive point and three negative points. The positive point must be in the positive-total fiber. This applies to every nonzero Walsh coefficient, so every character appearing in $g$ is constant on $X$. Choose the origin in $X$. All such characters are then one on $X$, and $g$ is invariant under translation by $\mathrm{span}(X)$. Thus $X$ is a linear space of size $M/2$ and dimension $k-1$. In the quotient of dimension $k+1$, the set $Y$ occupies exactly three distinct cosets $y_1,y_2,y_3$, all nonzero.

Let $p(w)$ count the coordinate images at a quotient point $w$. The cube equation is
$$
 3p(w)=\sum_{j=1}^3 p(w+y_j).
$$
On each coset of $D=\mathrm{span}\{y_1,y_2,y_3\}$ the maximum principle implies $p$ is constant. Indeed a point of maximum value forces all three neighbors to be maximal, and these moves generate the entire coset. If $d=\dim D$, then $d=2$ or $3$, and there are at most $2k/2^d$ occupied cosets. Consequently the coordinate images span a space of dimension at most $d+2k/2^d<k+1$ for $k\ge4$, a contradiction.

## 3. Equal orders

It remains to exclude $|U|<2M$ with $A=B=1$. Now $\mathbf1_U$ is the reduction of $g$ modulo two. Apply the proposition in [BinaryClassification.md](BinaryClassification.md) in dimension $2k$. If $d$ is the binary affine dimension of $U$, [Span.md](Span.md) already gives $d\ge k+2$. The only possible forms are therefore

* a quadratic one-set of polar rank at least four on a $(k+2)$-flat, or
* the symmetric difference of two affine $k$-flats meeting in dimension $k-r$, where $r=d-k\ge3$.

Both are excluded by [LowForms.md](LowForms.md), which uses [Extension.md](Extension.md) and [Eight.md](Eight.md). This proves the bound. $\square$

## 4. Consequences for the submitted reduction

A counterexample to the larger-support hypothesis of the conditional reduction would have no nonzero off-middle Walsh moment. It would therefore satisfy the cube equation and the bound proved here. The remaining size condition in that hypothesis can be strengthened to $|U|\ge2^{k+1}$ in a subsequent reduction, using a strict inequality when the automorphism orders differ. The bound applies to labeled masks. In the quotient identifying each mask with its complement it is $2^k$.

For a direct group-size version, let $\Pi$ denote the permutation group preserving the switching class of $G$, meaning those vertex permutations that send $G$ to a labeled graph of the form $G^u$. Each such permutation contributes two lifts to the full cube, differing by the complementary mask. The cut map on a complete underlying graph has exactly these two lifts. Since $H$ is also in the class up to isomorphism, counting relabelings gives
$$
 |X|=\frac{2|\Pi|}{|\mathrm{Aut}(G)|},\qquad
 |Y|=\frac{2|\Pi|}{|\mathrm{Aut}(H)|}.
$$
In particular $|\Pi|<2^{k-1}\min(|\mathrm{Aut}(G)|,|\mathrm{Aut}(H)|)$ rules out a collision, and more precisely a collision requires
$$
 |\Pi|\ \ge\ \frac{2^k}{1/|\mathrm{Aut}(G)|+1/|\mathrm{Aut}(H)|}.
$$
This counts unsigned vertex permutations in $\Pi$, with the factor of two for the signed lifts already included.
