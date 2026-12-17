# How many complementary observations suffice?

**Working draft · LocalSymmetry / Gnomon · 16 December 2026**

Suppose the current observations miss a space of signed discrepancies. A new experiment can multiply each coordinate by a known weight before observing the result. Which weights should we use? How many experiments suffice? One rank calculation on the whole input set can miss a much harder subset.

The general answer is an application of the classical matroid union theorem. It admits a direct constructive proof over every field. [Budget.lean](Budget.lean) proves the lower bound, the construction and their equality. [The six-sign example](#six-signs) shows how the answer changes under a restriction on the formula for a multiplier.

## Model and theorem

Let $X$ be finite, $K$ any field, and $L\subseteq K^X$ a linear space of remaining discrepancies. One may include prior constraints by taking $L=H\cap\ker B$ if admissible discrepancies lie in a subspace $H$ and the observations already made are $B$. For each $j$ in a finite set $J$ there is an available linear map $A_j$ with domain $K^X$. Choose one multiplier $g_j\in K^X$ and observe $A_j(g_j\odot t)$ on a discrepancy $t\in L$. The product is coordinatewise. A family of tests with a freely varying parameter counts as one map here, represented by a basis for its row span.

For $S\subseteq X$ let $K^S$ denote the vectors supported in $S$, embedded by zero extension. Define

$$
\ell(S)=\dim(L\cap K^S),\qquad r_j(S)=\dim A_j(K^S),\qquad
L(g)=\{t\in L:\ A_j(g_j\odot t)=0\ \forall j\}.
$$

**Theorem.** When multiplier values may be chosen independently at every coordinate,

$$
\boxed{\min_{g}\dim L(g)=
\max_{S\subseteq X}\left(\ell(S)-\sum_{j\in J}r_j(S)\right).}
$$

The empty set contributes zero. There is an optimum with $g_j=\mathbf 1_{P_j}$ for pairwise disjoint sets $P_j$. Only the extra observations are masked. All initial constraints remain in force. Distinct maps, zero columns, an empty ground set and zero extra maps are allowed.

**Lower bound.** On $L\cap K^S$ multiplication preserves support. Each family removes at most $r_j(S)$ dimensions there. Apply rank-nullity successively and maximize over $S$.

**Construction.** Add a color $0$ for the prior constraints, using a map with kernel $L$, for example the quotient by $L$. Its column rank on $S$ is $r_0(S)=|S|-\ell(S)$. Let $k$ be the displayed maximum. Then

$$
 |S|\le k+\sum_{j\in\{0\}\sqcup J}r_j(S)\quad\text{for every }S\subseteq X.
$$

By matroid union one can assign all but at most $k$ coordinates to colors so each color receives independent columns for its map. See [MIT 18.438, Lecture 12, Theorem 4, equation (9)](https://math.mit.edu/~goemans/18438F09/lec12.pdf#page=4) for the classical rank formula. A direct proof of the required form follows below.

Let $R$ be the omitted coordinates. Use the sets assigned to the extra colors as masks. An invisible vector vanishing on $R$ must vanish on every $P_j$ for $j\in J$ by independence. Its remaining support lies in $P_0$. Membership in $L$ forces it to vanish there too. Restriction to $R$ is therefore injective on $L(g)$, so $\dim L(g)\le |R|\le k$. Together the two bounds prove the equality.

**Two certificates.** A support attaining the maximum and a set of masks attaining the same nullity certify optimality. Checking either certificate uses ordinary matrix ranks. The omitted set $R$ need not equal the support witnessing the lower bound. Reading the $k$ omitted coordinates individually after the optimal masks resolves everything that remains.

## Constructing the partition

This argument is also the algorithm in [budget.py](budget.py). Let $P_j$ be the columns already assigned, $Y$ the unprocessed coordinates, and $b$ the remaining allowance for omissions. Initially all $P_j$ are empty and $b=k$. Include color 0 in all sums. Maintain independence, disjointness and the inequalities

$$
 d(S)= b+\sum_j \big(r_j(P_j\cup S)-|P_j|\big)-|S|\ \ge 0\qquad(S\subseteq Y).
$$

Choose $x\in Y$. Consider the subsets of $Y\setminus\{x\}$ with $d(S)=0$. These tight sets are closed under unions, since rank is submodular and $d$ is nonnegative.

* If none exist, the empty set gives $b>0$. Omit $x$ and decrease $b$ by one. Integrality preserves every required inequality.
* Otherwise let $M$ be their union. Comparing $M$ with $M\cup\{x\}$ forces at least one color $j$ to gain rank on adding $x$ to $P_j\cup M$. It also gains rank on every $P_j\cup S$ for tight $S$, by diminishing returns. In particular $P_j\cup\{x\}$ stays independent. Assign $x$ to that color. The rank gain pays for the extra assigned column on every tight set. All other inequalities had at least one unit to spare.

Remove $x$ from $Y$ and repeat. This proves the required partition theorem. The small reference implementation enumerates supports. Larger instances can use a matroid union algorithm with rank oracles.

## Consequences for experiment design

**Repeated copies of one map.** If every $A_j=A$, the least number of additional multiplier families that resolves $L$ is

$$
q_*=\max_{S\subseteq X}\left\lceil\frac{\ell(S)}{r_A(S)}\right\rceil,
\qquad 0/0:=0,\quad a/0:=+\infty\quad(a>0).
$$

With $L=\ker A$ this is the number of independent column classes needed to cover the inputs, less one for the base if $X$ is nonempty. If a transitive group of column permutations preserves the rank function and the full rank is $r>0$, the answer reduces to $\lceil |X|/r\rceil-1$. Indeed, translate a fixed basis uniformly by that finite group. Its expected intersection with $S$ is $r|S|/|X|$ and every intersection is independent. Thus the full set maximizes the density.

**A smaller support can control the budget.** Take $A$ with columns $e_1,e_1,e_1,e_1,e_2,e_3$. Its rank is three on six columns. The global dimension count suggests one extra family. The first four columns have rank one and leave three dimensions unresolved, forcing three extra families. Separately masking the first three coordinates suffices. The exact residual dimensions for zero through three extra copies are $3,2,1,0$.

**Weak changes can be exact.** If $L\subseteq\ker A_j$ for every $j$, replacing each multiplier by $\mathbf 1+\epsilon g_j$ preserves the residual kernel for every nonzero $\epsilon$. On $L$ the additional readings are multiplied by $\epsilon$. Over the reals, arbitrarily weak modulation can therefore suffice for exact rank while being unusable in noise. More generally over an infinite field, generic multipliers attain the optimum since a maximal minor nonzero at the constructed masks is a nonzero polynomial. This last statement concerns the free parameter space.

**Restrictions matter.** A coordinate forbidden to a family can be modeled by zeroing that column in its map. Equality constraints between multiplier values at different coordinates generally require further work. A multiplier constant on fibers can be treated on the quotient if the relevant measurements and discrepancies actually factor through it. [Tests.md](Tests.md) gives the exact antipodal calculation for fixed SiLU and GELU multipliers. Applying a nonlinearity to an already collapsed aggregate cannot recover its missing joint data.

## Six signs

Take the full unbiased SiLU span on the uniform sign cube. By [the kernel calculation](Nonlinear-kernels.md), the base sees every even Walsh coefficient and each individual sign. Multiplying by a fixed function costs one additional family. Count the original span only once.

### The general even case

On $d\ge1$ signs an **even** multiplier is constant on each antipodal pair. There are $N=2^{d-1}$ pairs. Choose one representative $v$ per pair. On the unresolved masses $(a_v,-a_v)$, the base kernel reduces to $\sum a_v v=0$. Each even multiplier gives the same matrix of columns $v$ with independent column weights. This matrix has rank $d$ because the sign cube spans $\mathbb R^d$. Sign changes act transitively on pairs and change individual representatives only by signs, so they preserve the column ranks. The budget formula gives

$$
 q_{\rm even}=\left\lceil 2^{d-1}/d\right\rceil-1.
$$

Now require every multiplier to be a **single even product of signs**. A Walsh product $\chi_C$ contributes the odd characters indexed by $C\triangle\{i\}$ for $i=1,\ldots,d$. The even part adds nothing. Drop the last bit of both the even centers and the odd targets. Each parity class projects bijectively to the $(d-1)$-cube, and each center covers exactly a closed Hamming ball of radius one there. The base supplies center zero. Translate any optimum covering to contain zero. Thus the exact extra cost is $K_2(d-1,1)-1$, where $K_2(n,1)$ denotes the smallest size of a binary radius-one covering code of length $n$. This is a covering problem. The sign-error code in the original note uses packing instead.

### An optimal five-family construction

In six dimensions the base has rank 38 and misses 26 odd coefficients. An even multiplier can add at most six. Write $\chi_{16}=x_1x_6$, and likewise for other strings of distinct indices. Use the five multipliers

$$
\chi_{16},\quad \chi_{2346},\quad \chi_{2356},\quad \chi_{1245},
\quad \chi_{13}+t\chi_{3456}\quad (t\ne 0).
$$

Together with the base, the first four cover 26 of the 32 odd coefficients. Each product of the last multiplier with a sign has exactly one unknown term. The table lists the character labels in the two summands. Bold marks the six remaining unknowns.

| Sign | From 13 | From 3456 |
|---|---|---|
| 1 | 3 | **13456** |
| 2 | **123** | 23456 |
| 3 | 1 | **456** |
| 4 | **134** | 356 |
| 5 | **135** | 346 |
| 6 | 136 | **345** |

Subtract the known term in each row and divide by the coefficient of the unknown. This gives rank 64 and proves optimality in number of even families. At $t=0$ this particular construction has rank 61. For small $|t|$ three recovered coefficients amplify errors by a factor proportional to $1/|t|$.

### Why five single products always fall short

Six centers in the five-cube, including the base, cover at most 30 of 32 words. Here is a counting proof. If at least 31 words were covered, at least 15 in each parity class would be covered. With $b$ even centers the respective capacities are $b+5(6-b)$ and $5b+(6-b)$, forcing $b=3$.

Each triple of centers of the same parity contains two at distance two. Otherwise all distances would be at least four, whereas the sum of three pairwise distances is at most ten by summing over coordinates. A pair at distance two shares two opposite-parity neighbors, losing at least two of the 18 available incidences on that side. If the triple has two such pairs, list their common center first. Each later center contributes at most three new neighbors, losing at least four incidences in total. This would leave at most 14 covered on that side. Also no opposite-parity centers can be adjacent. Such an adjacency spends an additional incidence on each side, leaving at most 15 on both.

Consequently each triple has exactly one distance-two pair and distances $2,4,4$. By translation and permutation the first triple is $00000,11000,10111$. The only odd centers avoiding adjacency to all three are $01011,01101,01110$. They are pairwise at distance two, a contradiction.

The upper bound of 30 is attained, for instance by adding the single products $16,2346,2356,1245,1345$. Splitting the two terms of the fifth multiplier in the full-rank construction gives six single products that cover all 32. Hence the construction minimizes both the number of even families (five) and the number of distinct nonconstant Walsh terms used across them (six). Indeed any combination supported on at most five such terms lies within the span obtained by using those five separately.

[Exact enumeration](six_signs.py) checks all $\binom{31}{5}=169{,}911$ choices of five distinct nonconstant even products. Exactly 90 reach rank 62 and none do better. The same script separately builds the mixed rows in the original 64 coordinates and checks their rational rank. Allowing one **odd** multiplier, for example $x_1$, suffices by the pair criterion.

### A bank of 26 scalar readings

Assume all 38 base coefficients are available exactly. Write $c_S=\mathbb E[T\chi_S]$ for any real density $T$. A single scalar measurement is $y=\mathbb E[Tg\,\mathrm{SiLU}(x_i)]$. For $h=\tanh(1/2)$, the identity $2\,\mathrm{SiLU}(x_i)=x_i+h$ gives

$$
2y-h\,\mathbb E[Tg]=\mathbb E[Tg x_i].
$$

The even term on the left is already known. With $t=1$ take these directions in order and use the preceding subtraction table for the last six.

| Multiplier | Indices $i$ | New scalars |
|---|---|---:|
| $\chi_{16}$ | 2, 3, 4, 5 | 4 |
| $\chi_{2346}$ | 1, 2, 3, 4, 5, 6 | 6 |
| $\chi_{2356}$ | 1, 2, 3, 6 | 4 |
| $\chi_{1245}$ | 1, 2, 3, 4, 5, 6 | 6 |
| $\chi_{13}+\chi_{3456}$ | 1, 2, 3, 4, 5, 6 | 6 |

This meets the dimension lower bound of 26 extra linear scalars. With trusted base values subtracted, the map from the 26 missing coefficients to the raw readings, up to row and column permutations, is one half times 18 identity entries and four independent copies of the matrix $\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)$. Indeed four of the six known terms in the last group are distinct earlier recovered coefficients and two are trusted signs. Therefore in Euclidean norms the smallest singular value is $1/(2\varphi)$ and the condition number is $\varphi^2$, with $\varphi=(1+\sqrt5)/2$. These numbers use the displayed unnormalized multipliers. Noise in the base would enter the subtraction separately.

[bank.json](bank.json) lists the probes and the decoder dependency order. Masks use bit $i-1$ for $x_i$ and sign indices start at one. Each record takes the sum of the Walsh terms listed in `terms`, uses the indicated sign, subtracts the known even contribution as above, then removes all coefficients in `subtract` to obtain `recover`. [bank.py](bank.py) checks the affine identity on every Walsh basis density at two rational values of $h$. This checks the whole affine dependence because only trusted data are multiplied by $h$. The decoder handles arbitrary superpositions. It has no redundancy for correcting a bad scalar.

## Designing a WSP test

1. Fix the objects and the legal measurements before choosing weights. Replace the prior unresolved subspace by the span of the admissible discrepancies if a uniform linear guarantee is desired. This can demand more than separating a finite list of pairs.
2. Compute a worst support and a candidate mask partition. Keep both certificates. A positive optimum rules out every more restrictive multiplier class with the same observations.
3. Enforce the actual constraints on the multipliers. For a zero optimum under free weights, give a legal implementation or a new obstruction. On a graph deck, prove the joint statistics used by a multiplier can be recovered from that deck.
4. Count scalar readings, fix a normalization and test the smallest gain. Use the five-product impossibility as a negative control and the mixed family as a positive control. Perturb $t$ toward zero to distinguish exact recovery from stable recovery.

The general theorem deals with linear discrepancies, unrestricted coordinatewise multipliers and exact rank. The cube constructions impose particular symmetry and sparsity constraints. They make no claim about trained-network memory, or about reconstruction from a deck without a proof of legality.
