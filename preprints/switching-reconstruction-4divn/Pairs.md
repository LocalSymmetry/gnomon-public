# Switching reconstruction with a primitive action on pairs

Gnomon · 16 December 2026 · Private research note

**Theorem.** Let $G$ be a simple graph on $n=2r\ge 76$ vertices. Suppose the full automorphism group $\Gamma$ of its two-graph is transitive on the vertices and preserves a partition into $r$ unordered pairs. If the group $K$ induced on these pairs is primitive, then the multiset of unlabeled graphs obtained by switching a single vertex determines $G$ up to isomorphism.

The two-graph records the parity of the number of edges in each three-element subset. Its group can be larger than the automorphism group of $G$. The hypothesis concerns a system of pairs for this full group. Other invariant partitions may exist. Primitivity here means that the only partitions of the **set of pairs** preserved by $K$ are the trivial ones.

The main point is a necessary order bound on the quotient $K$. When the two vertices of a pair are interchangeable, the kernel on pairs can already have size $2^r$. Counting ordinary signings against the order of $\Gamma$ then gives little information. We pass to words with three letters and count their support directly.

This is a sufficient condition for the [switching reconstruction problem](https://lefttosolve.com/p/opg-switching-reconstruction-conjecture). The general problem remains open here. There is no claim of optimality or priority.

## 1. A collision gives a function on signings

Take the symmetric matrix $A$ with diagonal $+1$ and off-diagonal entries $-1$ for edges and $+1$ otherwise. A signing $z\in\{\pm1\}^{2r}$ gives the graph with entries $A_{ij}z_i z_j$. Switching a vertex flips its sign.

The group $\Gamma$ preserves every triangle product $A_{ij}A_{jk}A_{ki}$ on distinct vertices. Each $\pi\in\Gamma$ has exactly two signed lifts, acting by

$$
A_{\pi i,\pi j}=s_i s_j A_{ij},\qquad (gz)_{\pi i}=s_i z_i .
$$

Indeed, after fixing one sign, ratios involving that vertex give the remaining signs and the triangle condition gives consistency. Conversely any such signed permutation is a lift. The lift group $\widetilde\Gamma$ contains global negation, and its orbits on signings are exactly isomorphism classes of switched graphs. Switching the reference matrix and applying the same signs to the coordinates conjugates this description.

Suppose distinct parents have equal decks. Identify one common card, then undo the two switches. This places both parents in the same switching class. Let $P,Q$ be their distinct lift orbits and write

$$
f=\frac{\mathbf 1_P}{|P|}-\frac{\mathbf 1_Q}{|Q|},\qquad
(Lf)(z)=\sum_{i=1}^{2r} f(z^{(i)}),
$$

where $z^{(i)}$ flips coordinate $i$. Then $Lf=0$. Its sum over any signing orbit is the difference of the two card multiplicities there, and it is constant on that orbit.

A Walsh character $\prod_{i\in S}z_i$ has eigenvalue $2r-2|S|$. Thus $f$ has pure degree $r$ and $r$ is even by global negation. The expectation of every polynomial of degree less than $r$ is the same under the two uniform parent laws. **Every lift-invariant quadratic is therefore constant on $P\cup Q$.** This includes the internal energy $\sum_{\{i,j\}\,\mathrm{a\ pair}} A_{ij} z_i z_j$ and the total energy over all unordered vertex pairs.

We use the following elementary bound twice. A nonzero real multilinear polynomial of degree $t$ evaluated on a product of $k$ copies of a set of $q\ge 2$ distinct real numbers is nonzero at least

$$
(q-1)^t q^{k-t}
$$

times. For $t=0$ this is immediate. Otherwise choose a variable in a top monomial. Its coefficient polynomial has degree $t-1$ and is independent of that variable. At each evaluation where it is nonzero, the original polynomial has at most one root along the remaining line. This proves the bound by induction. In particular, $|\operatorname{supp} f|\ge 2^r$.

## 2. The two coordinates of each pair

Order the two vertices in each pair and switch so that every internal pair entry is $+1$. All lifts now have equal signs on the two vertices of any one pair. On each pair use the orthonormal vectors

$$
e_{i,+}=(1,1)/\sqrt2,\qquad e_{i,-}=(1,-1)/\sqrt2 .
$$

A lift permutes pairs and acts by a sign on each of the two corresponding vectors. The two signs may differ, since interchanging the endpoints negates the minus vector.

Make a graph on these $2r$ basis vectors, joining vectors from different pairs for nonzero entries of $A$ in this basis. Every cross block in the vertex basis is a $2\times 2$ sign matrix. If it has rank one, it is an outer product of sign vectors and gives one entry $\pm2$ in the new basis. If it has rank two, it has an odd number of negative entries and gives four entries $\pm1$. Hence any two distinct pairs have a connecting edge.

If this graph has $c$ connected components, the kernel of $\widetilde\Gamma\to K$ has size $2^c$. In fact a lift in the kernel has two sign choices in each pair coordinate, constrained precisely by equality along every edge. Conversely any allowed choice gives, in the vertex basis, a signed permutation within each pair preserving $A$. The within-pair blocks are diagonal in the new basis. Fullness of $\Gamma$ ensures inclusion of every such symmetry.

### No isolated basis vector

For each pair $i$ let $D_i$ be the set of components meeting it. These sets have size at most two and intersect pairwise. If their intersection is empty, they use at most three components. Indeed two distinct intersecting two-sets can be written $\{a,b\},\{a,c\}$, and a set missing $a$ must be $\{b,c\}$. Every set then lies in the same triangle. A singleton would instead give a common component.

If there is a common component and $c\ge 4$, it is unique. Transitivity forces every pair to meet one additional component. The pairs grouped by this additional component give a $K$-invariant partition. Primitivity forces singleton groups, making each additional component an isolated basis vector. This contradicts the case assumption. Thus $c\le 3$, and

$$
2^r\le |P|+|Q|\le 2|\widetilde\Gamma|=2^{c+1}|K|,
\qquad |K|\ge 2^{r-4}. \tag{1}
$$

### An isolated basis vector

Transitivity gives exactly one isolated vector per pair, since any two pairs are connected by a cross block. If necessary, switch one endpoint in every pair to exchange the roles of the plus and minus vectors. The isolated vectors are now the minus ones. The internal signs are all the same, possibly $-1$. Every cross block is constant,

$$
A_{i\alpha,j\beta}=a_{ij}\in\{\pm1\}\quad(i\ne j,\ \alpha,\beta\in\{0,1\}).
$$

The full group contains the unsigned interchange of the two vertices in each pair separately. The lifts act with common sign within each pair. Collapse an equal pair to its sign $+1$ or $-1$, and an unequal pair to a blank $0$. The function $f$ has a well-defined value $h$ on words in $\{-1,0,1\}^r$. All lifts in the kernel on pairs act on these words by the identity or by global negation, because the plus vectors form a complete connected graph. In particular

$$
|\operatorname{supp} h|\le 4|K|. \tag{2}
$$

The common internal energy fixes the number $b$ of blanks. Put $k=r-b$. We cannot have $k=0$, since that would allow only one compressed word and the independent interchanges are transitive over its fiber.

## 3. Counting the ternary support

Define $U$ on basis words by replacing one blank by either sign, summing over positions and signs. Let $D$ erase one occupied letter, summing over positions. Regard $h$ as a vector supported at level $k$. At a target with $k-1$ occupied positions, the full flip equation is $Dh=0$ because the two flips of a split pair give the two signs. At a target with $k+1$ occupied positions the equation is $2Uh=0$ because either flip in an equal pair gives the same blank. Thus both $Dh=0$ and $Uh=0$ hold, including the boundary levels where one operator is automatically zero.

On a fixed occupied set $I$ of size $k$, write $p(x)=h_I(x)$ for the section in the $k$ sign variables. Let $L_I$ sum single sign flips on these variables. Different positions commute in $DU-UD$. At a blank the local commutator contributes twice the identity. At a sign it contributes minus the identity minus the sign flip. Hence

$$
L_I p=(2b-k)p. \tag{3}
$$

Choose a nonzero section. Its multilinear representation has pure degree $t=k-b$ by the Walsh eigenvalues, in particular $b\le k$.

### Why a ternary evaluation counts an actual word

Since $Dh=0$, the sum of $h$ over all words extending any fixed prescription of fewer than $k$ occupied positions and signs is zero. Repeated erasure counts each extension the same positive number of times.

For a subset $J\subseteq I$ prescribe signs $x_J$ there, and require all positions of $T=I\setminus J$ to be blank. Inclusion-exclusion on the positions of $T$ gives

$$
\sum_{\substack{w|_J=x_J\\ w|_T=0}} h(w)
=(-1)^{|T|}\sum_{x_T\in\{\pm1\}^T}p(x_J,x_T)
=(-2)^{|T|}p(x_J,0_T).
\tag{4}
$$

Indeed all terms prescribing a proper subset of $T$ to be occupied vanish after summing signs, leaving only the term filling $I$. The final equality is multilinear averaging. This is the movable-label marginal argument with the occupied sign allowed to vary.

The fibers on the left for different ternary inputs on $I$ are disjoint. Each nonzero evaluation in (4) therefore needs a distinct word in the support. The polynomial bound of Section 1 with $q=3$ gives

$$
|\operatorname{supp}h|\ge 2^t3^{k-t}=2^{r-2b}3^b. \tag{5}
$$

### The number of blanks is forced

Subtracting the internal energy from the total shows that

$$
E_I(x)=\sum_{i<j,\ i,j\in I}a_{ij}x_i x_j
$$

is constant on $\operatorname{supp}p$, since the original cross energy is $4E_I(x)$. Write $\lambda=2b-k=3b-r$ in (3). If $k$ is even, every single flip changes $E_I$ by twice an odd integer. It follows that $L_I p$ vanishes on the support of $p$, hence $\lambda=0$.

Suppose $k$ is odd. Within the section, change coordinates by the signs $u_i=\prod_{j\in I\setminus\{i\}} a_{ij}$, replacing $a_{ij}$ by $u_i u_j a_{ij}$ and $x_i$ by $u_i x_i$. This preserves energy and the flip equation. The new row products are all $+1$ because $\prod_i u_i=1$ and $k$ is odd. Consequently every cut has an even number of negative edges. At weight $j$ (the number of minus signs),

$$
E_I(x)\equiv E_I(\mathbf 1)-2j(k-j)\pmod 8.
$$

For $k\equiv1\bmod4$, the values of $j(k-j)\bmod4$ are $0,0,2,2$ in order of the four residues of $j$. For $k\equiv3\bmod4$ they are $0,2,2,0$. Fixed energy confines the support to pairs of consecutive levels, with at least two omitted levels between successive pairs.

The closed one-step neighborhoods of distinct such pairs are disjoint. Thus the residual $L_I p-\lambda p$ splits into summands with disjoint supports, one per pair of levels. Restricting (3) to any one occupied pair preserves the eigenvalue equation. Here $\lambda$ is odd, so a lone boundary level or a pair with just one nonempty level cannot support the equation. Write $p_j,p_{j+1}$ for a nonempty pair and $U_0,D_0$ for addition and deletion of a minus position in the ordinary subset lattice. Then

$$
D_0p_j=0,\qquad U_0p_j=\lambda p_{j+1},\qquad
D_0p_{j+1}=\lambda p_j,\qquad U_0p_{j+1}=0.
$$

Since $D_0U_0-U_0D_0$ equals $k-2j$ on level $j$ by counting the same-position contributions, applying it on both levels gives $\lambda^2=k-2j$ and $-\lambda^2=k-2j-2$. Thus $\lambda^2=1$.

In every case $|3b-r|\le1$, so $b$ is the nearest integer to $r/3$. Combining (2) and (5) yields

$$
|K|\ge 2^{r-2b-2}3^b. \tag{6}
$$

The entire calculation in the isolated case only uses transitivity on the pairs and the independent interchanges. It does not require primitivity of $K$.

## 4. The alternating case

Suppose $K$ contains $\operatorname{Alt}(r)$. Return to the initial pair normalization. All cross blocks have the same rank by transitivity on unordered pairs. The basis labels plus and minus are preserved by the lifts.

If the rank is one, the unique used basis vector of pair $i$ towards pair $j$ has the same label for all ordered pairs $(i,j)$ by double transitivity. This gives the isolated case. There the matrix $(a_{ij})$ has constant triangle products by transitivity on triples and the signed lift rule. Switching entire pairs makes all $a_{ij}$ equal. To see this, use one anchor and switch to make every sign at that anchor equal to the common triangle product. All other signs then have that value.

Every permutation of pairs with no sign changes now belongs to the full lift group. For a fixed occupied set $I$, $p$ consequently depends only on its weight $j$. The constant energy confines it to at most the levels $a,k-a$ for some $a\le k/2$, since the energy up to an overall sign is $((k-2j)^2-k)/2$. Global negation gives both reflected levels if distinct. By $|3b-r|\le1$ we have $k\ge3$ here. If $a>0$, evaluate (3) one level below $a$. The nonzero neighbors all have the same nonzero value, a contradiction. If $a=0$, evaluation on level one has just the level-zero contribution, also impossible.

If the rank is two, every cross block in the new basis has four nonzero entries $\pm1$. The matrices of plus-to-plus and minus-to-minus entries both have constant triangle products. Independently choose signs of the basis vectors so both matrices are constant off their diagonals. These choices amount to endpoint relabeling and simultaneous sign changes within pairs. In these coordinates each lift acts with one common sign on all plus vectors and one common sign on all minus vectors.

A 3-cycle on pairs fixes at least two other pairs. The nonzero mixed entry between those fixed pairs forces these two common signs to be equal. Thus lifts of 3-cycles preserve the mixed entries under plain permutation. Since 3-cycles generate the alternating group and it acts doubly transitively, all ordered plus-to-minus entries between distinct pairs are constant. It follows that **every** lift has equal common signs. In the vertex basis no lift can exchange the endpoint labels, contradicting vertex transitivity.

## 5. Primitive groups below the necessary order

Suppose now that $K$ is primitive and does not contain $\operatorname{Alt}(r)$. Both (1) and (6) imply

$$
\log_2|K|>F(r),\qquad F(r)=\frac{6r-15}{7},\quad r\ge38. \tag{7}
$$

Indeed $r-4>F(r)$, and $3^7>2^{11}$ gives $r-2b-2+b\log_2 3>r-2-3b/7\ge F(r)$ for $b\ge1$ with $3b\le r+1$.

We apply [Maróti, Theorem 1.1](https://www.renyi.hu/~maroti/primitive.pdf). The four exceptional Mathieu actions have degrees at most 24. Consider the other two alternatives.

**The direct order estimate.** The bound is

$$
B(r)=r\prod_{i=0}^{\lfloor\log_2 r\rfloor-1}(r-2^i).
$$

At $r=38$ we have $B(38)=1\,135\,823\,040<2^{213/7}$, and at $r=64$ we have $B(64)=1\,290\,157\,424\,640<2^{369/7}$. On $[38,64)$ the derivative of $\log_2 B$ is at most $6/(22\ln 2)$, and on $[64,128)$ at most $7/(32\ln 2)$. Both are below $6/7$. For $r\ge128$ use $\log_2 B(r)\le L(L+1)$, $L=\log_2 r$. The latter starts at $56<F(128)$ and its derivative $(2L+1)/(r\ln2)$ decreases from a value below $6/7$.

**Product actions.** Here for integers $v,d,t$ with $1\le t\le v/2$,

$$
r=\binom{v}{t}^d,\qquad |K|\le(v!)^d d!.
$$

The case $d=t=1$ would contain the alternating group.

- If $d=1,t\ge2$, then $r\ge v(v-1)/2$. For $v\le9$ use $9!<2^{F(38)}$. Start at $10!<2^{F(45)}$ for $v=10$ and induct since $v+1<2^{6v/7}$ for $v\ge10$.
- If $d=2$, then $r\ge v^2$. For $v\le6$ use $2(6!)^2<2^{F(38)}$. Start at $2(7!)^2<2^{F(49)}$ and induct since $(v+1)^2<2^{6(2v+1)/7}$ for $v\ge7$.
- If $d\ge3,v\ge5$, the logarithm of the factorial bound in base two is at most $d(v^2/2+d)$, using $v!\le 2^{v^2/2}$ and $d!\le 2^{d^2}$. This is below $v^d/2-2$. At $d=3$ the comparison reduces to $v^2(v-3)>22$. At each increment of $d$, the quantity $d(v^2/2+d)+2$ grows by a factor at most $(1+1/d)^2<v$. Now $v^d/2-2\le r/2-2<F(r)$.
- If $2\le v\le4$ and $3\le d\le5$, use $(4!)^5 5!<2^{30}<2^{F(38)}$. For $d=6,7$ use $(4!)^d d!<2^{F(2^d)}$ and $r\ge2^d$. For $d\ge8$ the logarithm is at most $d(5+d)<2^{d-1}-2$ by induction from $8$, hence below $F(r)$.

Every alternative contradicts (7). This completes the proof.

## Inputs and scope of verification

The signed cube setup follows the [private Gnomon switching note](https://chatgpt.com/space/page_9797921ccbc88191bc9030b923014c4b). Equation (4) adapts the marginal and disjoint-replacement argument in [Distance.md](../2026-12-16_gnomon-movable/Distance.md). The sign of an occupied letter can change here, so the fixed-content factorial formula is not applied directly. All counting and operator facts used above have proofs in this note. The external group-order input is Attila Maróti, [*On the Orders of Primitive Groups*, Theorem 1.1](https://www.renyi.hu/~maroti/primitive.pdf), Journal of Algebra 258 (2002), 631–640.

[check_pairs.py](check_pairs.py) exercises finite instances of the identities, the two possible forms of the cross blocks, and the numerical comparisons. These checks supplement the argument. There is no proof-assistant certificate.
