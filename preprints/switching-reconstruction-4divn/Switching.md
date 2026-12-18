# Switching reconstruction from orbit size and orbit parity

Private Gnomon research note, 16 December 2026. These are paper proofs. The general conjecture and the open reductions remain unsettled here. The last section distinguishes prior results from the deductions in this note.

## 1. The signed action

Let $G$ be a finite simple graph on $V$ with $n=|V|\ge5$. Write $A_{ii}=1$ and, off the diagonal, put $A_{ij}=-1$ for an edge and $+1$ for a nonedge. For a signing $x\in\{\pm1\}^V$, the matrix $D_x A D_x$ describes a graph $G(x)$, where $D_x$ is the corresponding diagonal matrix. Changing one coordinate of $x$ performs one vertex switch. The two signings $x,-x$ describe the same labelled graph.

Let $\Gamma$ preserve the products $A_{ij}A_{j\ell}A_{\ell i}$ on distinct triples. This is the automorphism group of the two-graph. Each $\pi\in\Gamma$ admits exactly two lifts $(\pi,s)$ satisfying
$$
A_{\pi i,\pi j}=s_i s_j A_{ij}.
$$
Indeed, the pair ratios $A_{\pi i,\pi j}A_{ij}$ have product one around every triangle. Fix one vertex, choose its sign, and recover all the others by their ratios to it. The diagonal convention respects the formula. These lifts form a group $\widetilde\Gamma$ of order $2|\Gamma|$ with action $((\pi,s)x)_{\pi i}=s_i x_i$. This group includes global negation and acts by isometries of the Hamming cube. Two signings are in the same orbit precisely when the graphs they describe are isomorphic. The stabilizer of $x$ projects bijectively onto $\operatorname{Aut}(G(x))$.

Suppose $G,H$ have identical switching decks, including multiplicities. A single matched pair of cards supplies a relabeling under which both parents belong to this cube. Indeed, relabel one switched graph to the other and undo the two switches. Take the parents to have signings $x,y$. If their orbits $P,Q$ are distinct, define
$$
f=\frac{\mathbf1_P}{|P|}-\frac{\mathbf1_Q}{|Q|},\qquad L=\sum_{i\in V}X_i,
$$
where $X_i$ flips coordinate $i$ on functions. Then $Lf=0$. To see this, the sum of $L(\mathbf1_P/|P|)$ over any orbit $C$ is the number of neighbors of $x$ in $C$, since this number is the same everywhere in $P$. The matching gives the same sum for $Q$, and $Lf$ is constant on each orbit. The converse follows by the same count.

The characters $\chi_S(z)=\prod_{i\in S}z_i$ give eigenvalues $n-2|S|$ for $L$. Since $f$ is even under global negation, a collision requires $n=2k$ with $k$ even. For the rest of the note assume a collision, hence $n\ge8$. Both orbit laws agree on every polynomial of degree below $k$, in particular on second moments.

## 2. Minimum support forces a matching

This section first works for an arbitrary nonzero real cube function $h$ with $Lh=0$ on $2k$ coordinates. The commuting flips give
$$
h=\exp(\mathrm i\pi L/4)h,\qquad
h(u)=2^{-k}\sum_v\mathrm i^{d(u,v)}h(v).
$$
Indeed each factor in the exponential is $(I+\mathrm iX_j)/\sqrt2$. Thus $\|h\|_\infty\le 2^{-k}\|h\|_1$. This forces support at least $2^k$. For $f$ the norm on the right uses $\|f\|_1=2$, giving $|P|,|Q|\ge2^{k-1}$ individually.

At support exactly $2^k$, the magnitude is constant on the support. Translate one supported point to the binary origin. Equality in the triangle inequality at every supported point implies that for any two supported binary vectors $u,v$,
$$
\mathrm i^{d(u,v)}h(v)=h(u).
$$
In particular every supported vector has even weight, and $d(u,v)\equiv |u|+|v|\pmod4$. It follows that all supported vectors are pairwise orthogonal over $\mathbb F_2$. Their span has dimension at most $k$ by nondegeneracy of the dot product, so the support itself is a $k$-dimensional subspace after translation.

At each unit vector $e_i$, the equation $Lh(e_i)=0$ must cancel the term $h(0)$. Thus there exists $j\ne i$ with $e_i+e_j$ supported. Two distinct such pairs cannot meet, by orthogonality. They form a perfect matching whose $k$ pair vectors span the support. Toggling a single pair reverses the sign of $h$. The matching is intrinsic, since its vectors are exactly the distance-two differences of points in the support. Consequently any signed permutation preserving the support permutes the matched pairs through its permutation part.

### A gap that allows unequal orbit sizes

We use the binary Reed–Muller weight gap. For $k\ge2$, a nonzero word in $RM(k,2k)$ has weight $2^k$ or at least $3\cdot2^{k-1}$. See [Krotov, Lemma 3](https://arxiv.org/pdf/1811.00015). Here the code consists of Boolean polynomials of degree at most $k$ on $2k$ binary variables.

Scale $f$ to $a\mathbf1_P-b\mathbf1_Q$ with positive coprime integers $a,b$. Its dot product with any binary-coordinate monomial of degree below $k$ vanishes over the integers, by substituting $(1-z_i)/2$ into the moment assertion. Reducing modulo two gives a nonzero codeword in $RM(k,2k)$. Indeed $RM(k-1,2k)^\perp=RM(k,2k)$, since products of the indicated monomials omit a variable and the two dimensions sum to $2^{2k}$.

If one coefficient is even, one orbit alone has at least $2^k$ points. If both coefficients are odd, the codeword support is $P\cup Q$. Either it has at least $3\cdot2^{k-1}$ points or the perfect matching conclusion above applies. In particular, **unless $\Gamma$ preserves a perfect matching**, every collision requires
$$
|\Gamma|\ \ge\ 3\cdot 2^{k-3}.
$$
Here each orbit has at most $2|\Gamma|$ points. If the two parent automorphism groups have orders $a_G,a_H$, the stronger necessary bound is
$$
\frac{2|\Gamma|}{a_G}+\frac{2|\Gamma|}{a_H}\ \ge\ 3\cdot 2^{k-1}.
$$
For the one-even-coefficient case the latter also uses the individual lower bound $2^{k-1}$ for the other orbit.

## 3. Primitive two-graph groups

**Theorem A.** Every simple graph on $n\ge92$ vertices whose two-graph group acts primitively on the vertices is switching reconstructible. A primitive action is transitive and admits no invariant partition apart from the singleton and one-part partitions.

**Proof.** Primitivity precludes the matching of §2. If $\Gamma$ contains $A_n$, all triple products are equal. The class therefore consists of switchings of the empty graph or of its complement, by the triangle-ratio argument. Within either class the edge count determines the unordered sizes of the two parts, since the complete bipartite representative has $t(n-t)$ edges. The deck determines the edge count $e$ by summing card edge counts to get $n(n-1)+(n-4)e$. This handles the trivial two-graphs.

For all other cases, [Maróti, Theorem 1.1](https://www.renyi.hu/~maroti/primitive.pdf) supplies the following alternatives. We verify the strict bound $|\Gamma|<3\cdot2^{n/2-3}$ in each relevant one.

1. The four Mathieu exceptions have degree at most $24$.
2. The order is bounded by $B(n)=n\prod_{0\le i<\lfloor\log_2 n\rfloor}(n-2^i)$. At $92$, the product is $25\,397\,942\,169\,600<26\,388\,279\,066\,624=3\cdot2^{43}$. Up to $128$ from below, the derivative of $\log_2 B(n)$ is at most $7/(60\log_e2)<1/2$. At $128$ and beyond use $\log_2 B(n)\le\log_2 n(1+\log_2 n)$. This upper bound starts at $56<128/2-3$ and has derivative $(1+2\log_2 n)/(n\log_e2)$, decreasing and below $1/2$.
3. In product action $n=\binom mt^\ell$ and $|\Gamma|\le(m!)^\ell\ell!$, with the group containing $(A_m)^\ell$. By complementing subsets take $1\le t\le m/2$.
   - If $\ell=1$, the case $t=1$ has already been handled. Otherwise $n\ge m(m-1)/2$. For $m\le14$ use $14!<3\cdot2^{43}$. For $m\ge15$ start with $15!<2^{15\cdot14/4-2}$ and induct using $m+1<2^{m/2}$.
   - If $\ell=2$, then $n\ge m^2$. For $m\le9$ use $2(9!)^2<3\cdot2^{43}$. For $m\ge10$ start with $2(10!)^2<2^{10^2/2-2}$ and induct using $(m+1)^2<2^{m+1/2}$.
   - For $\ell\ge3$ and $m\ge5$, the logarithm to base two is at most $\ell(m^2/2+\ell)$ by $\log_2m\le m/2$ and $\log_2\ell\le\ell$. This is below $m^\ell/2-2$. Indeed at $\ell=3$ this reduces to $m^2(m-3)>22$, and each increase of $\ell$ multiplies $\ell(m^2/2+\ell)+2$ by at most $(1+1/\ell)^2< m$.
   - Even allowing $2\le m\le4$, for $\ell\le7$ use $24^7\,7!=23\,115\,815\,976\,960<3\cdot2^{43}$. For $\ell\ge8$ use $\ell(5+\ell)<2^{\ell-1}-2\le n/2-2$, starting at $8$ and doubling the right-hand exponential at each step.

All alternatives contradict §2. This argument uses Maróti's classification-based theorem and does not require a database enumeration of primitive groups. $\square$

## 4. Odd vertex orbits

**Theorem B.** Suppose $\Gamma$ has an odd-sized vertex orbit. A collision forces exactly two odd-sized orbits. After the change of reference below, the signing of either parent sums to $\pm1$ on each of those two orbits and to zero on every other orbit. In particular, four or more odd-sized orbits suffice for reconstruction.

**Proof.** Fix an odd-sized orbit $B$ and set $u_i=\prod_{j\in B}A_{ij}$, using the diagonal convention in §1. For any lift $(\pi,s)$,
$$
u_{\pi i}=s_i\left(\prod_{j\in B}s_j\right)u_i.
$$
Consequently $A'=D_u A D_u$ is invariant under every ordinary permutation in $\Gamma$. The change of reference replaces the signing $z$ by $u z$ coordinatewise. The group now acts by the ordinary permutations in $\Gamma$ and global negation. This step justifies using ordinary orbit sums even for a group originally given by signed lifts.

Let $\alpha(z)$ be the vector of sums of $z$ over the vertex orbits of $\Gamma$, using the new reference. The matrix $\alpha(z)\alpha(z)^\top$ is constant on each signed orbit and has degree at most two. Thus the two parent matrices agree by §1. Their vectors agree up to sign, since equal real outer products have this property. Choose the same vector $\alpha$ for both, replacing a signing by its negative if needed.

The support of $f$ is now confined to the two layers of sum vectors $\alpha,-\alpha$. The minimum possible distance between these layers is $\|\alpha\|_1$, since a flip changes one entry by two. If $\|\alpha\|_1>2$, their one-step neighborhoods are disjoint. The nonzero restriction $g$ of $f$ to the $\alpha$ layer, extended by zero, therefore satisfies $Lg=0$ on its own.

On a vertex orbit $C$, let $U_C$ send a basis signing to the sum of its single flips from minus to plus in $C$, and $D_C$ do the reverse. All the $U_Cg,D_Cg$ lie in different layers, so each vanishes separately. On this layer
$$
(D_CU_C-U_CD_C)g=-\alpha_C g,
$$
because flips at distinct coordinates cancel and the remaining coefficient is the number of minuses less the number of pluses. Thus all $\alpha_C=0$, a contradiction. Hence $\|\alpha\|_1\le2$. Since $n$ is even, a positive even number of orbits have odd size. Each contributes at least one to this norm. This proves the claim. $\square$

The proof in fact gives $\|\alpha\|_1\le2$ whenever some reference graph in the switching class is invariant under the entire two-graph group. The odd orbit furnishes such a reference explicitly.

## 5. Two fixed vertices and ordinary subset orbits

This section addresses the fixed-point assumption of [R2.H2.R1.H2](https://lefttosolve.com/p/opg-switching-reconstruction-conjecture.R2.H2.R1.H2). The displayed triple condition there preserves parity of the three edge indicators. Repeated arguments supply no extra restriction, since the graph is simple. Thus its fixed vertices are precisely the fixed points of $\Gamma$.

Assume that two distinct vertices $a,b$ are individually fixed by **all** of $\Gamma$. We need no extra degree or partner hypotheses. By Theorem B, any collision has no further odd-sized vertex orbit. Choose the reference $A'$ of §4 with $B=\{a\}$, so all entries in row $a$ are $+1$. Write $W=V\setminus\{a,b\}$ and $m=n-2$. The group $K$ induced by $\Gamma$ on $W$ consists exactly of those permutations preserving both the graph described by $A'|_W$ and the vertex colors $\tau_i=A'_{bi}$. Indeed such permutations extend fixing $a,b$ and then preserve $A'$, and conversely every $\pi\in\Gamma$ preserves $A'$ and fixes both vertices. The colors cannot be constant, since a constant value makes the transposition $(a\,b)$ preserve all triple products.

Normalize each signing to have value $+1$ at $a$. Parent isomorphism classes are now pairs $(s,Kx)$ with $s\in\{\pm1\}$ the value at $b$ and $x\in\{\pm1\}^W$. The cards have classes
$$
(-s,K(-x)),\quad (-s,Kx),\quad (s,Kx^{(i)})\quad(i\in W)
$$
from $a,b,W$, respectively, where the superscript is a single flip. Since $m>2$, the majority determines $s$. The two minority cards determine the unordered pair of orbits $\{Kx,K(-x)\}$. Therefore, for distinct parents with identical decks the only possibility is
$$
Kx\ne K(-x),\qquad
\{\!\{Kx^{(i)}:i\in W\}\!\}=\{\!\{K(-x)^{(i)}:i\in W\}\!\}.
$$
In this display the separator inside the braces denotes multiset comprehension. Conversely these conditions give a collision in the given switching class, with either fixed value of $s$. This equivalence presupposes the actual full group fixes $a,b$. A chosen subgroup with fixed points would not suffice.

### The lower-shadow test

Set $m=2r$. Here $r=n/2-1$ is odd and at least three. By Theorem B each $K$-orbit in $W$ has balanced signs in $x$. Write $S=\{i:x_i=+1\}$, so $|S|=r$, and let $\mathcal P=KS$, $\mathcal Q=K(W\setminus S)$. These disjoint families have equal size $v$. The residual deck condition is equivalent to
$$
\#\{T\in\mathcal P:R\subset T\}
=\#\{T\in\mathcal Q:R\subset T\}
\quad\text{for each }R\in\binom W{r-1}.
$$
Indeed, summing over each orbit of $(r-1)$-sets counts the downward cards of one parent multiplied by $v$. The two counts are constant on each orbit. Complementation exchanges the two families and exchanges upward with downward cards, so the downward test suffices. In design terminology the two families form an $(r-1)$-trade on $2r$ points with block size $r$.

### The minimum is impossible for this group

**Theorem C.** Every such collision satisfies
$$
v=[K:K_S]\ge3\cdot2^{r-2},
$$
where $K_S$ fixes $S$ setwise. Thus a smaller index rules out the collision.

**Proof.** The difference $h=\mathbf1_{\mathcal P}-\mathbf1_{\mathcal Q}$ on the residual cube satisfies $L_W h=0$ by the card count. The weight gap in §2 gives the claim unless $2v=2^r$. In that case §2 gives a $K$-invariant perfect matching, all pair toggles reverse the sign of $h$, and the entire support is obtained by toggling arbitrary matched pairs. Since every signing is balanced, each matched pair has opposite signs. Hence the support consists of all transversals of the matching. The two endpoints of a pair have the same vertex color. Indeed every supported signing balances each $K$-orbit by Theorem B, so a pair toggle could not join distinct vertex orbits.

Let $M=A'|_W$. The quantity $z^\top Mz$ is constant on the support, since $K$ preserves $M$ and the two families are related by negation. Order the coordinates inside each pair and parameterize the signings as $(t_i,-t_i)$ independently for each pair $i$. The coefficient of $t_i t_j$ must be zero for distinct pairs. Thus every intervening $2\times2$ block has zero mixed difference
$$
M_{11}-M_{12}-M_{21}+M_{22}=0
$$
in its local coordinates.

Suppose a member of $K$ fixes every pair as a set and swaps one of them, $i$. In the block from $i$ to an unswapped pair the rows coincide. For another swapped pair, simultaneous swapping gives a block of the form $\left(\begin{smallmatrix}p&q\\q&p\end{smallmatrix}\right)$. Zero mixed difference gives $p=q$. The endpoints of $i$ thus have identical adjacencies to every outside vertex and identical colors. The single swap at $i$ therefore belongs to $K$. It reverses the sign of $h$ on the support, contradicting $K$-invariance.

Thus the action of $K$ on the $r$ pairs is faithful. Orbit-stabilizer would give $2^{r-1}=v\mid |K|\mid r!$. Yet the exponent of two in $r!$ is $\sum_{j\ge1}\lfloor r/2^j\rfloor=r-s_2(r)$, where $s_2$ is the binary digit sum. This follows by summing separately for each binary digit. An odd $r\ge3$ has at least two ones. This is impossible. $\square$

### An orbit of size two

**Theorem D.** If a collision with the two fixed points has a $K$-orbit of size two in $W$, there must also be a $K$-orbit of size divisible by four.

**Proof.** Write $C=\{p,q\}$ for the size-two orbit. Every supported signing balances every $K$-orbit. At $z^{(p)}$ for a supported $z$, only flips at $p,q$ can restore the required balance. The equation $L_W h=0$ therefore gives $h(z^{(p,q)})=-h(z)$.

For any other $K$-orbit $D\subset W$, the quantity
$$
z_p\sum_{j\in D}(M_{pj}-M_{qj})z_j
$$
equals the cross term $\sum_{i\in C,j\in D}M_{ij}z_i z_j$ and is constant on the support by $K$-invariance and global negation. Toggling $C$ negates it, so it vanishes. If no $D$ distinguishes $p,q$, they have the same outside adjacencies and the same vertex color, and their transposition in $K$ is again impossible. For a distinguishing $D$, transitivity makes every difference $M_{pj}-M_{qj}$ equal to $+2$ or $-2$, and an element exchanging $p,q$ interchanges those two sets. The two sets have equal size. Vanishing of the displayed cross term and balance on $D$ force each set separately to have zero sign sum. Both sizes are even, as required. $\square$

## 6. An elementary verification of the binary weight gap

For completeness, a nonzero binary polynomial function in $RM(j,N)$, $0\le j\le N$, has weight at least $d=2^{N-j}$ and no weight strictly between $d$ and $3d/2$. Induct on $j$, starting with constants. If $S$ is its support of weight $w<3d/2$ and $j\ge1$, then $S$ is a nonempty proper subset since $3d/2<2^N$. The difference of the function with any translate has degree at most $j-1$ and weight at most $2w<3d$. Thus every nonzero difference has weight exactly $2d$ by induction, and some difference is nonzero. In particular $w\ge d$.

Suppose $w=d+s$, $0<s<d/2$. The subgroup of translations fixing $S$ has order $h$, a power of two. Every other translate meets $S$ in $s$ points. Counting ordered pairs of points of $S$ by their difference gives
$$
w^2=hw+(2^N-h)s,\qquad
hd=d^2+(2-2^j)ds+s^2.
$$
Write $s=2^a b$ for odd $b$ and $d=2^{a+c}$, so $c\ge2$ and $1\le b<2^{c-1}$. Dividing by $2^{2a}$ on the right gives an odd positive integer, which must be one because $hd$ is a power of two. Hence
$$
2^{2c}+(2-2^j)2^c b+b^2=1.
$$
In particular $b^2\equiv1\pmod{2^{c+1}}$. If $b>1$, exactly one of $b-1,b+1$ has 2-adic valuation one, so the other is divisible by $2^c$, impossible since $b+1\le 2^{c-1}$. With $b=1$ we obtain $2^c=2^j-2$, also impossible for $c\ge2$. This proves the weight gap.

## 7. Scope and comparison

- The [Open Problem Garden conjecture](https://garden.irmacs.sfu.ca/op/switching_reconstruction_conjecture) and the [formal target](https://lefttosolve.com/p/opg-switching-reconstruction-conjecture) concern ordinary simple graphs, with each switch represented once. The condition $n\ge5$ ensures a matched card exists and excludes the four-vertex obstruction. At $n=4$ the empty graph and the four-cycle both yield four copies of the claw. [Stanley (1985)](https://math.mit.edu/~rstan/pubs/pubfiles/63.pdf) already proved reconstruction for $4\nmid n$ and the edge and degree identities. [Cavaleri, Donno and Spessato (2026), §1](https://arxiv.org/abs/2611.13901) survey the known cases including the computational result below 16 and discuss analogous signed and colored problems. Their Proposition 4.9 treats unequal color sizes. The residual problem in §5 is balanced.
- The individual $2^{k-1}$ signing bound follows already from [Jane Tan (2023), Theorems 5.17 and 5.18](https://ora.ox.ac.uk/objects/uuid%3A5b6d514c-241f-4a77-8fa2-55fd069df278/files/dbg257f65g), whose §5.2 credits joint work with Brendan McKay and Béata Faller. Their general result also gives refinements at individual distances. Here the group in the estimate is the two-graph group. The extra factor of $3/2$ in the necessary group order when there is no invariant matching comes from combining the equality structure with the binary weight gap, including the case of unequal parent orbit sizes.
- [Cameron and Spiga, §§3–5](https://arxiv.org/pdf/1407.5288) use the same primitive-group theorem to study the existence of asymmetric members of switching classes. That existence statement alone would not establish reconstruction of every member. Theorem A uses a lower bound on the size of each putative collision instead. The cutoff $92$ is sufficient. No optimal cutoff or literature priority is asserted.
- The [fixed-vertex reduction](https://lefttosolve.com/p/opg-switching-reconstruction-conjecture.R2.H2) has separate branches with at most one and exactly two globally fixed vertices. Theorem B uses the parity of all vertex orbits and therefore also detects obstructions without any fixed vertices. Theorems C and D further restrict the two-fixed-vertex branch. We have no proof ruling out the remaining complementary orbit trades under the specified graph automorphism group.
- At the level of arbitrary groups there is an obstruction to a stronger conclusion. Take $r\ge3$ odd, partition $2r$ points into pairs, and allow precisely the permutations generated by pair permutations preserving the order inside each pair and by swapping endpoints in an even number of pairs. The two transversal orbits are complementary and have identical lower shadows, since any partial transversal of size $r-1$ extends in exactly one way to each sign. This group cannot be the full color-preserving graph group needed in §5, by Theorem C. Treating it as a counterexample to Stanley would omit the realizability condition.

These results leave the unrestricted problem open, including for general imprimitive or intransitive groups at orders divisible by four. They are independent of whether the vertex count is a power of two. No proof assistant check or external submission has been performed.
