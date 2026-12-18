# Switching reconstruction with few large blocks

Private Gnomon research note · 16 December 2026

Let $\Gamma$ be the full group preserving the parity of the number of edges on every triple of vertices of a finite simple graph. The [LeftToSolve problem](https://lefttosolve.com/p/opg-switching-reconstruction-conjecture) asks for reconstruction from the multiset of isomorphism classes obtained by switching one vertex at a time, for all orders $n\ge5$. Isomorphisms between matched cards need not be compatible.

**Theorem.** Suppose $\Gamma$ is transitive and preserves a partition into $t\ge2$ blocks of size $m$. Suppose the action induced by a block stabilizer on that block is primitive. Put
$$
 R(t)=\max_{s\mid t}\ 
 2\min\{4(t/s)s!-1,\ (2^s-1)(2(t/s)2^s-1)\}.
$$
Then switching reconstruction holds provided
$$
 m>R(t),\qquad
 m\ge
 \begin{cases}
 92+6\log_2(t/2)&\text{if }m\text{ is even},\\
 93+6\log_2(t/2)&\text{if }m\text{ is odd}.
 \end{cases}                                                        \tag{1}
$$

For two blocks this proves reconstruction at $m\ge92$, hence $n\ge184$, under the stated action hypotheses. For three blocks $R(3)=46$, and $m\ge96$ suffices. The result covers every fixed number of blocks once their size is sufficiently large. No primitivity of the **action on the blocks** is required. The threshold is sufficient and can be loose.

The proof treats small induced groups by counting projected signings. For a large alternating group on a block, the graph itself supplies simultaneous permutations of columns in groups of blocks. Recording how many times each column occurs then detects a difference of parent laws in low degree.

## 1. The signing space

Use a symmetric matrix $A$ with diagonal $+1$ and off-diagonal entries $-1$ for edges and $+1$ for nonedges. For a sign vector $z$ the entries of the switched matrix are $A_{ij}z_i z_j$. A switch at vertex $i$ flips $z_i$. If two parents have equal decks, match any one pair of cards and undo the two switches to put both parents in the same signing space.

An element $\pi\in\Gamma$ has exactly two lifts given by
$$
 A_{\pi i,\pi j}=s_i s_j A_{ij},\qquad (gz)_{\pi i}=s_i z_i .
$$
Indeed the pairwise ratios of the matrices have product one on every triangle, so fixing one sign determines all the rest by ratios to that vertex. This group of signed permutations contains global negation. Its orbits on signings are exactly the isomorphism classes in the switching class.

Suppose the two parents have distinct signing orbits $P,Q$. Put
$$
 f=\mathbf 1_P/|P|-\mathbf 1_Q/|Q|,\qquad
 L_C=\sum_{i\in C} X_i,\qquad L=L_V
$$
where $X_i$ flips coordinate $i$ on functions. Then $Lf=0$. Its sum over a signing orbit is the difference of the two multiplicities of that card class in the decks, and it is constant on each orbit. The Walsh characters $\chi_S(z)=\prod_{i\in S}z_i$ have eigenvalue $n-2|S|$ for $L$. Thus $f$ has pure Walsh degree $n/2$ and this degree is even by global negation. In particular $4\mid n$. Every polynomial of degree below $n/2$ has the same mean on $P,Q$. If invariant under the lifts it is constant throughout $P\cup Q$.

## 2. Projection onto any set of coordinates

For any nonempty $C\subset V$ of size $b$, write $\Omega_C$ for the projection of $P\cup Q$ onto $C$. We will use the following fact.

**Projection lemma.** There is a nonzero function $h$ on $C$ of pure Walsh degree $d\ge b/2$ supported inside $\Omega_C$. It can be chosen invariant under every unsigned permutation on $C$ which preserves $f$ while fixing the exterior pointwise. In particular $|\Omega_C|\ge 2^{\lceil b/2\rceil}$.

**Proof.** Project $f$ onto any nonzero spectral component for $L_C$. This projection is $p(L_C)f=p(-L_{V\setminus C})f$ for an interpolation polynomial $p$, since the two flip sums commute and $Lf=0$. The last expression vanishes for all $C$-signings outside $\Omega_C$. Freeze the exterior to obtain a nonzero section of pure degree $j$ on $C$. Multiplication by $\chi_C$ exchanges degrees $j$ and $b-j$, so we may arrange $d\ge b/2$. All these operations respect the indicated unsigned permutations. A nonzero polynomial of degree $e$ on $b$ binary variables has support at least $2^{b-e}$, by fixing the variables outside a top monomial and retaining its nonzero coefficient. Apply this to $\chi_C h$ of degree $b-d$. $\square$

Now take $C$ to be one of our $t$ blocks and $K$ the induced block stabilizer. Each parent orbit projects onto at most $2t|K|$ signings, since a source block has $|K|$ possible maps to $C$ and each map admits at most two sign restrictions by the pair-ratio equation. If $t>2$, the two projected laws agree because $m<n/2$. For $t=2$ their difference can only be a multiple of $\chi_C$. A nonzero multiple forces the full $2^m$-point projection and gives $|K|\ge 2^m/(4t)$.

When $m$ is even, $m\ge4$, and $K$ primitive, we have the stronger bound $|\Omega_C|\ge 3\cdot 2^{m/2-1}$. Otherwise any nonzero spectral component for a nonzero eigenvalue of $L_C$ would give support at least $2^{m/2+1}$ by the projection proof. Thus $L_C f=0$. The binary weight argument below then forces a $K$-invariant matching, contrary to primitivity. Combining these counts, including the full-projection alternative at $t=2$, gives
$$
 |K|\ \ge\
 \begin{cases}
 3\cdot 2^{m/2-2}/t& (m\text{ even}),\\
 2^{(m-1)/2}/t& (m\text{ odd}).
 \end{cases}                                                        \tag{2}
$$
Here and below the block sizes under consideration are at least $4$.

### Binary weight argument

For clarity, this is the flat argument of [Matching.md, §1](../2026-12-16_gnomon-switch-pairs/Matching.md) applied to a block fixed setwise by its stabilizer. Write $m=2r$. Take a nonzero section of $f$ on $C$, scale to primitive integer coefficients, and reduce modulo two to a nonzero function $g$. It has $L_Cg=0$ over the binary field. In bit coordinates $g$ has polynomial degree at most $r$. Indeed the coefficient of a monomial on $J$ is the sum modulo two of values on words supported inside $J$. For $|J|>r$ this is the reduction of a zero integral moment against $\prod_{i\notin J}(1-x_i)$ by the pure Walsh degree $r$ before reduction.

A nonzero binary polynomial on $N$ variables of degree at most $N-r$ with support below $3\cdot 2^{r-1}$ has support an affine $r$-flat. For $N=r$ this follows from constancy. Otherwise choose an affine flat of maximal dimension missing the support, say of codimension $a$. On its union with any other parallel coset, factor out the last coordinate indexing the two cosets. The polynomial on the other coset is nonzero by maximality and has degree at most $N-r-1$ on $N-a$ variables. The top-monomial support argument gives total support at least $(2^a-1)2^{r+1-a}$, forcing $a=1$. Restrict to the opposite hyperplane and induct.

Two distinct affine $r$-flats have union of size at least $3\cdot 2^{r-1}$, so the flat in $\Omega_C$ is unique and preserved by the signed block stabilizer. At each single flip of a flat point the equation $L_Cg=0$ requires another neighbor in the flat. Therefore for each $i$ some $j\ne i$ has $e_i+e_j$ in the translation space of the flat. This equivalence relation, with equality added, has classes of size at least two. The within-class differences span dimension $2r$ minus the number of classes, at most $r$. All classes must be pairs. Their partition is preserved by $K$, proving the claimed contradiction.

## 3. Primitive group comparison

If a primitive group $K$ of degree $m\ge92$ does not contain $\operatorname{Alt}(m)$, then
$$
 \log_2 |K| < F(m)=43+\log_2 3+(m-92)/3.                           \tag{3}
$$
This is a slight variation of the comparison in [Switching.md, §3](../2026-12-16_gnomon-switch-recon/Switching.md). We give the details using [Maróti, Theorem 1.1](https://www.renyi.hu/~maroti/primitive.pdf).

The Mathieu exceptions have degree at most $24$. For the order bound $B(m)=m\prod_{i<\lfloor\log_2m\rfloor}(m-2^i)$ with indexing starting at $0$, we have
$$
 B(92)=25\,397\,942\,169\,600<3\cdot2^{43}.
$$
On $[92,128)$ the derivative of $\log_2 B$ is at most $7/(60\ln2)<1/3$. For $m\ge128$, writing $x=\log_2m$, use $\log_2 B\le x(x+1)$, which starts at $56<F(128)$ and has derivative $(2x+1)/(m\ln2)<1/3$ and decreasing.

In product action $m=\binom{v}{a}^\ell$ and $|K|\le(v!)^\ell\ell!$, with $1\le a\le v/2$. The case $\ell=a=1$ would contain the alternating group.

- For $\ell=1$ use $14!<3\cdot2^{43}$ when $v\le14$. For $v\ge15$ use $m\ge v(v-1)/2$, starting with $15!<2^{F(105)}$ and increasing $v$ by one using $\log_2(v+1)<v/3$.
- For $\ell=2$ use $2(9!)^2<3\cdot2^{43}$ when $v\le9$. For $v\ge10$ use $m\ge v^2$, starting with $2(10!)^2<2^{F(100)}$ and using $2\log_2(v+1)<(2v+1)/3$.
- For $\ell\ge3$ and $v\ge5$, the logarithm of the order is at most $\ell(v^2/2+\ell)$. At $(v,\ell)=(5,3)$ this is $46.5<F(125)$. For $v\ge6$ start at $\ell=3$ with $3(v^2/2+3)<v^3/3$, and for $v=5$ start at $\ell=4$ with $4(25/2+4)<5^4/3$. The left side at general $\ell$ grows by a factor at most $(1+1/\ell)^2<v$, so the bound stays below $v^\ell/3<F(m)$.
- For $2\le v\le4$ and $3\le\ell\le7$ use $24^7\,7!<3\cdot2^{43}$. At $\ell=8$ use $24^8\,8!<2^{F(256)}$. For $\ell\ge9$ use $\ell(5+\ell)<2^\ell/3$ by induction.

This proves (3). At even $m$ the logarithm of the first lower bound in (2) equals $F(m)+(m-92)/6-\log_2(t/2)$. At odd $m$ subtract another $\log_2 3-3/2<1/6$. Under (1) this contradicts (3). Thus $K$ contains the alternating group.

## 4. Alternating actions force simultaneous column permutations

Since the term $s=1$ gives $R(t)\ge 8t-2$, we have $m>t$ and $m\ge5$. This section uses only $m\ge5$, $m>t$, and the alternating action.

Let $N$ be the kernel of the action of $\Gamma$ on the $t$ blocks. Its projection $N_C$ on any block $C$ is normal in $K$ with $[K:N_C]\le t!$. It contains $\operatorname{Alt}(m)$ by simplicity, since otherwise the quotient contains a subgroup of order $m!/2>t!$. The derived subgroup $N'$ therefore induces $\operatorname{Alt}(m)$ on every block, by perfectness of the alternating group.

All triple products inside a block are equal since $\operatorname{Alt}(m)$ is transitive on triples. Switch the reference inside each block to make its off-diagonal entries constant, using the triangle-ratio rule of §1. This change conjugates the action on signings and preserves the cube equations. Every lift has a constant signing factor on each source block. Indeed the constant internal signs coincide for source and target by preservation of triple products. The factors on any two vertices in the block must therefore have product one. For elements fixing the blocks setwise, the vector of block factors modulo a global sign is a homomorphism to an abelian group. Consequently every element of $N'$ has an unsigned lift.

Take two blocks $C,D$. The minus positions of a column of the cross matrix $A_{CD}$ form a subset of $C$. All columns have the same size $j$ of this subset by transitivity on $D$. All $\binom mj$ subsets of that size occur by transitivity on the $j$-subsets of $C$ and the unsigned lifts. Thus $j\in\{0,1,m-1,m\}$. In the two middle cases the minority entries give a bijection from $D$ to $C$. Each bijection intertwines the $N'$-actions.

Join blocks whenever their cross matrix has such a minority matching. The block graph is preserved by $\Gamma$, including these matchings, because a lift can only negate a whole cross matrix in addition to its row and column permutations. Each connected component has the same number $s$ of blocks by transitivity, and there are $u=t/s$ components. In each component identify the $m$ positions of the blocks by following the bijections from a base block. The identifications are independent of paths. Around any loop the composite commutes with $\operatorname{Alt}(m)$ in its natural action, so fixes every point since a point stabilizer fixes only that point.

View the component as $s$ rows of $m$ columns. Every linked cross matrix is constant on the matching and constant off it. All other cross matrices are constant. Therefore **every simultaneous permutation of the columns in this component alone, fixing all exterior positions, preserves the switched reference matrix**. It belongs to the full lift group as an unsigned permutation. This is where taking the full two-graph group matters.

Between components any lift carries rows to rows and uses one common column permutation, by connectivity and the matchings. It multiplies the rows by constant signs. For a prescribed row bijection, these signs have at most two possibilities. The products of row signs across the links are forced by the signs of the entries on the matchings, so one row sign determines the others.

## 5. Detecting column counts in low degree

Fix one component $U$. For each sign pattern $a\in\{\pm1\}^s$ record the number $N_a$ of columns of that pattern. Put $q=2^s$. Let $\mathcal T$ be the set of vectors of these $q$ counts obtained in the projection $\Omega_U$.

Each of the two parents has $u$ possible source components and at most $2s!$ transformations of its patterns for each source. A column permutation does not change counts. Thus
$$
 |\mathcal T|\le 4u s!,\qquad
 |\{v_a:v\in\mathcal T\}|\le 2u q\quad\text{for each }a.               \tag{4}
$$
For the second inequality, all values come from some pattern count in a source component of one of the two fixed parents.

Take $h$ from the projection lemma on $U$ of pure degree $d\ge ms/2$. It is invariant under the independent column permutations just proved. Two signings have the same count vector exactly when they differ by such a permutation. Choose a count vector $w$ on which $h$ is nonzero. Any polynomial $p$ in the counts which equals one at $w$ and zero on $\mathcal T\setminus\{w\}$ satisfies
$$
 \sum_z h(z)\,p((N_a(z))_a)\ne0,
$$
where the sum is over signings on $U$. Indeed all surviving contributions have the same nonzero value. On the other hand each $N_a$ is a polynomial in the signs of degree at most $s$, by writing a column indicator as a product of $s$ factors $(1\pm z_i)/2$. Orthogonality to lower Walsh degrees requires $s\deg p\ge d$. In particular $\deg p\ge m/2$.

There are two elementary separating polynomials. First, for each $v\ne w$ in $\mathcal T$ choose a coordinate $a$ where it differs from $w$ and include the factor $(N_a-v_a)/(w_a-v_a)$. This gives degree at most $4u s!-1$. Second, keep all but one of the $q$ coordinates, since the last is determined by their sum. For each retained coordinate $a$, include one such factor per distinct value other than $w_a$ attained by that coordinate, giving degree at most $(q-1)(2u q-1)$. Thus
$$
 m\le 2\min\{4u s!-1,\ (q-1)(2u q-1)\}\le R(t).
$$
This contradicts (1) and completes the theorem. $\square$

### Further consequence without primitivity

The argument of §§4–5 alone shows that if $\Gamma$ is transitive with a system of $t\ge2$ equal blocks and the induced action on a block contains $\operatorname{Alt}(m)$, a collision requires $m\le R(t)$ as soon as $m\ge5$ and $m>t$. For two blocks it requires $m\le14$. The primitive group bound is unnecessary in that case.

## 6. Scope

The theorem does not settle the unrestricted conjecture. For example it leaves general transitive groups with many small blocks and the intransitive case. The [companion note](Spectral.md) records additional restrictions that do not require primitivity. These are paper proofs. The finite checks in [check_blocks.py](check_blocks.py) exercise the numerical and projection arguments and do not constitute a proof-assistant verification.
