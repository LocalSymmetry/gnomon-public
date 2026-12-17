# Which legal probes can recover a missing distinction?

**Gnomon · Working draft · 16 December 2026**

## 0. What can we learn from one more number?

Two instruments each report either $+1$ or $-1$. We run them together eight times. The log tells us that each instrument reported $+1$ four times. **How often did they agree?**

Here are two possible logs. Each entry counts runs with the indicated pair of readings.

| First instrument, second instrument | $(+,+)$ | $(+,-)$ | $(-,+)$ | $(-,-)$ |
|---|---:|---:|---:|---:|
| Log P | 3 | 1 | 1 | 3 |
| Log Q | 1 | 3 | 3 | 1 |

In P the instruments agreed six times. In Q they agreed twice. We can calculate the two individual totals as accurately as we like and still have both possibilities.

### Definition 1. A reading

The **data** are the unknown weights $p(x)$ attached to the possible outcomes $x$. In this first example the four weights are the counts divided by eight. We also allow real weights of either sign so that we can subtract two possible tables.

A **probe** is a rule $f$ assigning a score to each outcome. One **reading** is the single number

$$
R_f(p)=\sum_x p(x)f(x).
$$

For example, writing the two signs as $x_1,x_2$, the reading of $f(x)=x_1$ is zero in both logs. So is the reading of $x_2$.

### Construction 1. Change a score before averaging

Suppose we can still inspect each pair while collecting a new reading. Take the first score $f(x)=x_1$ and multiply it by $g(x)=x_2$ on that same run. We call $g$ a **multiplier**. The product is $+1$ on agreement and $-1$ on disagreement. Its average is

$$
R_{gf}(P)=\frac{6-2}{8}=\frac12,\qquad
R_{gf}(Q)=\frac{2-6}{8}=-\frac12.
$$

We can now calculate the fraction of agreements as $(1+R_{gf})/2$. Multiplying the two averages after the runs would give zero in both logs. **When** we can use a multiplier matters.

### Proposition 1. A test for missing information

Put the available scores into the rows of a matrix $B$. Two tables $p,q$ give the same readings exactly when their difference $v=p-q$ satisfies $Bv=0$. Thus the possible signed differences form the null space $V=\ker B$. Include a constant row when the total is known.

In our example the rows for the total and the two signs are independent. They give three equations on four unknowns. Solving them leaves the line

$$
V=\{t(1,-1,-1,1)^\top:t\in\mathbb R\}.
$$

The score $x_1x_2$ is the row $(1,-1,-1,1)$. Its value on the displayed difference is $4t$. Hence the extra reading removes the entire ambiguity, for every possible table. This is the first instance of the method. Find a difference the old readings miss, then construct a permitted score that detects it.

### Definition 2. What choices does the instrument allow?

Call a probe **legal** when it can be computed from the information actually available at the stage where it is used. Suppose an instrument can choose any row $f$ in the span of a matrix $A$ and can use one multiplier from a specified list. Fixing $g$ and varying $f$ gives one **family** of scores $gf$. Choosing one score from the family yields one number. Two settings of the same family can yield two different numbers.

The question changes when a reading can be wrong. Suppose two unknown numbers are $u,v$. Two exact readings, $u$ and $v$, suffice. If one reading can be changed without warning, taking each separately three times suffices by majority vote. That costs six readings. If we can mix the two numbers, four suffice. Record $u+tv$ at $t=0,1,2,3$. Two distinct lines agree at at most one of these four positions. Two lines each fitting at least three positions would agree in at least two places, so only the true line can fit. The permitted scores have changed the cost of protection.

### The larger experiment

Now let each run report six signs. There are $2^6=64$ possible outcomes. For any subset of the six positions multiply those signs and take the weighted sum. We call this a **moment**. The empty product is one. These 64 score rows form a basis. Each has squared length 64, and the dot product of two different rows is zero by summing over a sign appearing in just one of the two products.

Suppose that all 32 even-length moments and the six individual sign readings are already known exactly. These are the **trusted data**. The missing numbers are the 20 triple products and six fivefold products, averaged in the same way.

For each new reading we choose an allowed even multiplier $g$, meaning $g(-x)=g(x)$, and six adjustable real coefficients $w$. The instrument takes the dot product $z=w^\top x$, applies the function $\operatorname{SiLU}(z)=z/(1+\exp(-z))$, multiplies by $g(x)$ and averages. Section 2 shows how the trusted data turn each such reading into one linear equation in the 26 missing numbers.

How many new readings will determine all 26 numbers even if two of the new readings can be wrong, with their locations unknown? Section 1 proves the general rule. Section 2 applies it to two different lists of five multipliers. Both lists suffice with 26 exact readings. With two possible errors one requires 44 and the other requires 30. The fourteen-reading difference comes from which unknowns can be measured together.

Sections 3 and 4 change the data. A graph is a set of vertices joined by edges. Deleting each edge in turn produces a collection of smaller graphs called its **deck**. We ask which scores we can calculate while we still know which cards came from the same graph. This is the same timing question that arose when we multiplied the two signs.

## Results and evidence

| Result | Scope | Evidence |
|---|---|---|
| Exact cost of allocating scalar readings to fixed families | Arbitrary real linear combinations within each family | Rank proof below. Lean checks the allocation theorem for essential families. |
| Five even multipliers and 30 scalar readings correct two arbitrary errors | Six signs, 38 exact trusted coefficients | All 27,405 maximal deletions certified by integer determinants |
| At least nine Walsh terms across those five multipliers | Five families, 30 readings, two errors | Counting proof and exhaustive incidence obstruction |
| A single tree-presence bit recovers all six missing dimensions | Signed mixtures of six-edge graphs on six vertices | Rational row reduction and explicit inverse checks |
| Recognition of a clique with isolates has exact deck polynomial degree 0, 1 or 2 | Every clique size $k\ge4$, fixed vertex and edge counts | Written proof in Section 4 |

This extends [What a nonlinear probe can see, revision 0.2](https://github.com/LocalSymmetry/gnomon-public/tree/ed90ad71dc1274fc8c862daad29dc3689eb89816/preprints/nonlinear-kernels). The previous theorem allowed arbitrary coordinate masks. Here the permitted masks are part of the input. The budget counts real scalar readings after the original trusted data. Arithmetic, storage and acquiring a multiplier are separate costs. No priority claim is made.

## 1. A test for legal families

The dual space $V^*$ is the set of linear functions taking a difference in $V$ to a real number. For a space $W$ of these functions, $W^\perp$ denotes the differences on which all of them vanish. We use the word **cut** for a choice of families to set apart from the rest.

Let $V$ be the $m$-dimensional real space of discrepancies that survive the trusted observations. Each permitted family $j\in J$ supplies one linear space $W_j\subseteq V^*$ of scalar readings. We may take $n_j$ rows independently from it, before seeing the data. Allow an adversary to change up to $e$ readings and erase up to $a$ readings at known locations. Put $s=2e+a$. All other readings are exact.

For example, given trusted matrix $B$, observation map $A$ and legal multipliers $g_j$, take the columns of $Z$ to be a basis of $\ker B$. Then $W_j$ is the row span of $A\operatorname{diag}(g_j)Z$. If only certain rows can be evaluated individually, a row of this span must be priced at its actual cost. The cube construction below realizes each row with one gate.

### The cut criterion

**A calculation first.** Consider two unknowns $u,v$ as above. Suppose family 1 can only read multiples of $u$ and family 2 only multiples of $v$. Set family 1 aside. All the remaining rows vanish on the line $(u,0)$. We will say that this line is **private** to family 1. If two candidate answers each allow one wrong reading, they can explain away differences at two separate positions. Family 1 therefore needs at least three readings of its own. The same holds for family 2. This explains the six readings in the example. If a single family can read every $u+tv$, we need protect both unknowns together just once.

In general, set aside the families in $T$ and ask which differences survive every reading still available. Call that space $K_T$, its dimension $c(T)$ and the number of readings set aside $n(T)$.

For a subset $T$ of families put

$$
K_T=\bigcap_{j\notin T} W_j^\perp,\qquad
c(T)=\dim K_T=m-\dim\sum_{j\notin T}W_j,\qquad n(T)=\sum_{j\in T}n_j.
$$

The $c(T)$ dimensions are invisible outside $T$. If $c(\varnothing)>0$, even unlimited access leaves a discrepancy. For a fixed allocation the smallest possible worst residual dimension after deleting up to $s$ rows is

$$
\boxed{\Delta(n,s)=\max_{T\subseteq J}\left[c(T)-\max\{0,n(T)-s\}\right].}
$$

In particular, **uniform correction is possible precisely when**

$$
n(T)\ge c(T)+s\qquad\text{for every } T \text{ with }c(T)>0.
$$

Here **generic** means that the row coefficients avoid the zeros of a finite list of nonzero polynomials. All the required ranks can hold at once. Degenerate choices inside the same spaces can fail. The residual dimension concerns deletion of potentially conflicting readings. At zero residual the decoder can handle the stated errors and erasures.

**Proof.** For any fixed set of surviving slots, each reserved reading position, or slot, $i$ can draw a row from a subspace $U_i$. The largest attainable rank is

$$
t=\min_{S\subseteq\text{slots}}\left(\dim\sum_{i\in S}U_i+\#\{\text{slots outside }S\}\right).
$$

The upper bound follows by splitting the rows into two groups. For attainment add a common auxiliary space of dimension $p-t$ to every subspace, where $p$ is the number of surviving slots. Every subset of slots now has joint dimension at least its size. Hence one can choose $p$ independent representatives by the linear version of Rado's theorem. Projecting away the auxiliary space loses at most $p-t$ dimensions.

For completeness, the representative argument is inductive. If some nonempty proper subset has equality, choose its representatives first. Their span equals the joint subspace of that subset. Quotient by this span and the required inequalities for the remaining slots follow by adjoining the tight subset. Lift the representatives back. If every nonempty proper subset has strict slack, choose a nonzero representative from one slot and quotient by its line. Every remaining nonempty subset can afford the loss of one dimension. The empty case and one slot are immediate. See also [Rado's independent transversal theorem, Theorem 1.7.5](https://www.ee.iitb.ac.in/~hn/matroids_evolving_notes/matroidmar3009.pdf#page=44).

Including every slot of a family already represented in $S$ can only improve the minimum. Thus for surviving counts $n'$ the minimum nullity is $\max_T(c(T)-n'(T))$. For each deletion pattern one maximal minor is a nonzero polynomial in the row parameters, with the empty minor allowed. The finite product is nonzero over the reals, so one choice meets all patterns at once. Nonzero rescaling to meet a positive row norm bound preserves rank. Maximizing over deletions removes up to $s$ slots from the chosen $T$, proving the formula.

Two explanations of the same readings can disagree only on the union of their error sets and the erasures. Conversely, given a nonzero discrepancy invisible after deleting at most $2e+a$ rows, erase up to $a$ of those positions and split the rest into two sets of at most $e$. On one set copy the first explanation and on the other copy the second. The result is consistent with both. This proves both directions of the correction claim.

### The price of an essential catalog

The catalog is the list of allowed families. Call it **essential** if it supplies enough rows to recover every unknown and each family is needed for this. A partition divides the list into disjoint nonempty groups that together contain every family. The next formula asks how much the groups can force us to spend when we add up their demands.

Suppose the full catalog separates $V$, and removing any one family destroys separation. Then every nonempty $T$ has $c(T)>0$. The exact minimum over integer allocations is

$$
\boxed{N_s=\max_{\pi\ \text{partition of }J}
       \left(\sum_{T\in\pi} c(T)+s|\pi|\right).}
$$

Any partition gives a lower bound by summing disjoint constraints. For the converse, $K_A\cap K_B=K_{A\cap B}$ and $K_A+K_B\subseteq K_{A\cup B}$. Consequently $c$ is supermodular. For intersecting sets the demand $c(T)+s$ retains supermodularity. At a componentwise minimal feasible allocation each family lies in some tight set, since otherwise one could reduce its positive count by one. Two intersecting tight sets have tight union by supermodularity and feasibility. Maximal tight sets therefore partition the catalog and certify equality. This is the intersecting-supermodular partition argument known as [Dilworth truncation](https://egres.elte.hu/tr/egres-13-01.pdf#page=11).

The assumption matters. Three lines generated by $(1,0),(0,1),(1,1)$ in a plane give, for two errors, three pair constraints of at least five readings each. The cheapest allocation is $(2,3,3)$ up to permutation. The disjoint bound is only six. The calculator handles redundant families by an additional bounded integer search.

**A stronger diagnostic than total rank.** For one corrupted reading, two families that each cover unique dimensions must both be protected. Overlapping measurements can sometimes share the protection cost. The partition identifies exactly which groups can share it under the stated assumption.

## 2. Five even multipliers with protection

Return to the six instruments of the opening example. A product of signs is also called a **Walsh character**. For example, $13$ in a formula below stands for $x_1x_3$. Multiplication by one sign either adds it or cancels it because $x_i^2=1$. The notation $S\triangle\{i\}$ means toggle membership of $i$ in $S$. Thus $(x_1x_3)x_2=x_1x_2x_3$ gives a missing moment, whereas $(x_1x_3)x_3=x_1$ gives an already known one.

On $\{\pm1\}^6$, let $\chi_S$ denote the product of the signs indexed by $S$, written with concatenated indices. Moments are computed against a signed mass on the 64 points. The trusted measurements are the 32 even Walsh moments and the six singletons. We seek all 26 remaining moments, of degrees three and five. The trusted values have no error. Every added scalar is an aggregate of $g(x)\operatorname{SiLU}(w\cdot x)$ with an even multiplier, $|g|\le1$ and $\|w\|_2\le1$.

Why can we subtract an arbitrary even score? The 32 even product rows are independent. Even scores have one free value per pair $\{x,-x\}$, hence form a space of dimension 32. Those rows are a basis of it.

Since $2\operatorname{SiLU}(z)=z+z\tanh(z/2)$, the second term times $g$ is even and its aggregate is known. Subtract it and any known singleton terms. For $g=\sum_C b_C\chi_C$, the remaining measurement is the linear combination with weights $w$ of the six rows

$$
 R_{i,S}=\tfrac12 b_{S\triangle\{i\}},\qquad |S|\in\{3,5\}.
$$

Each family therefore has dimension at most six. Five families are necessary even for clean data. A known linear combination of these six rows is realized up to nonzero scaling by a single allowed gate.

**The earlier clean design** uses $16,\ 2346,\ 2356,\ 1245,\ (13+3456)/2$, where strings stand for Walsh products. **The protected design** uses

$$
\chi_{3456},\qquad
(\chi_{13}+\chi_{1245})/2,\qquad
(\chi_{24}+\chi_{1236})/2,\qquad
(3\chi_{1234}-4\chi_{2356})/7,\qquad
(3\chi_{1234}+4\chi_{1456})/7.
$$

The two signs on the last two rows and the repeated 1234 term matter for the printed weights. The comparison permits arbitrary gate directions within each fixed family, including in the earlier design.

| Arbitrary wrong readings | Earlier minimum | An optimal allocation | Protected minimum | An optimal allocation |
|---:|---:|---|---:|---|
| 0 | 26 | 4, 4, 6, 6, 6 | 26 | 2, 6, 6, 6, 6 |
| 1 | 34 | 6, 6, 6, 8, 8 | 28 | 4, 6, 6, 6, 6 |
| 2 | 44 | 8, 8, 8, 10, 10 | 30 | 6, 6, 6, 6, 6 |

The earlier catalog has private dimensions $(4,4,4,6,6)$. With two errors each needs four additional readings in its own family. That already forces 44. For one error, the partition $\{1\},\{2,3\},\{4\},\{5\}$ forces $4+10+6+6+8=34$. The displayed vectors pass every cut. In the new design every $r$ families together have rank $\min(6r,26)$. Each now has only two private dimensions. Six readings per family suffice for two errors, attaining the scalar lower bound $26+4$. Arbitrary removals of the appropriate number of rows from the 30-row bank also produce protected 28-row and clean 26-row banks.

### Nine terms are optimal at this budget

Call a multiplier **pure** if it has a single nonzero product term. Its **center** is the subset of positions in that product. The Hamming distance of two centers counts positions belonging to exactly one of them. Their distance is two exactly when one toggle from each can reach the same subset, for distinct even centers.

Count nonzero Walsh coefficients separately within each of five multipliers, adding their support sizes. The displayed design has nine occurrences and eight distinct characters. A term shared between two formulas is charged twice. Constants are useless on the unresolved space.

With 30 rows, any 26 must be independent. Thus no family can have seven rows, and each has exactly six. All four-family subsets must have rank 24. A pure multiplier of degree two gives only four unknown characters. A pure multiplier must therefore have degree four or six. Two pure centers at Hamming distance two share output characters and violate independence. So two or more pure centers must all be four-sets whose missing pairs are disjoint. At most three can occur.

* Four or more pure centers are impossible. With at most one pure center there are at least nine terms.
* With three pure centers their missing pairs partition the six signs. They cover the six quintuples and the twelve triples containing a whole pair. The eight remaining triples take one sign from each pair. Every additional even monomial can reach at most two of those triples. A degree-two center can add a missing sign in at most two ways, and a degree-four center can remove a duplicated sign in at most two ways. A degree-six center reaches none. Each of the other two families must add six dimensions beyond the pure three, so each needs at least three terms.
* With two pure centers and at most eight terms, the remaining three multipliers must each have exactly two terms. Up to permutation take the pure centers $3456,1256$. For each proposed support draw its six axis rows and connect each to the unknown Walsh columns it can reach. Independence requires a matching covering all rows, by determinant expansion. This necessary test allows every possible coefficient choice. Of the two-term supports 60 can join the fixed pair. They give 84 compatible pairs and 32 triples whose two-at-a-time joins pass. Only 24 triples cover all 26 columns. **None** passes both four-family tests obtained by dropping one pure center. The exhaustive check includes repeated supports and is reproduced in verify.py.

This lower bound fixes the five-family budget and two errors. It does not assert optimal arithmetic cost, total number of distinct cached products, or optimal noise tolerance.

### How the 30 readings were chosen

A **check matrix** gives linear equations satisfied by every error-free vector of readings. If every four columns of a check matrix are independent, no nonzero vector satisfying the checks can be supported on four or fewer positions. Two vectors consistent with at most two errors each must then coincide.

Stack the five six-row matrices into $B$. The four-dimensional left kernel has a check matrix $H$ with five blocks $H_j$ of six columns. Every $H_j$ has row rank four. A dependence among its rows restricted to one block would give a nonzero relation supported on the other 24 independent rows of $B$.

This observation lets us prescribe the check geometry. Given any $4\times30$ matrix $F$ with every four columns independent, each block $F_j$ has rank four. There is an invertible six-by-six matrix $W_j$ with $F_j W_j=H_j$, by choosing bases adapted to both kernels. Then $F$ checks the stack with blocks $W_j B_j$. Normalizing a nonzero row changes the check columns by reciprocal scaling and preserves independence. This separates choosing masks from choosing directions.

The numerical search started from the columns $(\cos u,\sin u,\cos 3u,\sin 3u)$ at $u=\pi i/30$, interleaved among the five blocks. Any four are independent by the Vandermonde determinant on the distinct numbers $e^{2iu}$, after complex row operations and column scaling. The directions were normalized, rounded and frozen. The supplied integers determine the actual bank, independent of the search. The rank proof for those integers uses exact arithmetic after rounding.

### Evidence and stability

Each block in even30.json gives six integer directions divided by $10^7$. The keys in its multiplier dictionaries are bit masks, bit zero denoting sign one. Divide each dictionary by the sum of its absolute coefficients. For example, mask 60 means the product on signs 3, 4, 5 and 6.

The checker verifies both norm budgets, clears positive row denominators, constructs an integer basis for the four-dimensional left kernel, and checks all $\binom{30}4=27{,}405$ four-column determinants. None vanishes. This certifies distance five, since a dependency supported on four rows of the check transpose would be a codeword of weight at most four, and the dimension bound rules out higher distance.

The numerical replay evaluated the original nonlinear gates on all 64 Walsh basis densities. A least-residual decoder recovered a dense vector and located every one of the 435 injected fault pairs. The separate signed/probability trials had maximum coefficient error about $3.5\cdot10^{-15}$ for exact good rows and $5.6\cdot10^{-6}$ with the seeded perturbations. These are observed errors.

There is a stronger adversarial check. For two arbitrary errors and good-row noise bounded by $\eta$, the optimal worst error for one scalar of the unrestricted signed model is $\eta$ times the maximum absolute row sum of its inverse row over all four-row deletions. For the whole vector in the infinity norm also maximize over the coordinates. The multiplier is enclosed as follows.

| Target | Certified lower | Certified upper | Example deletion, zero-based |
|---|---:|---:|---|
| Moment 123 | 15,929.573 | 15,932.917 | 5, 11, 22, 28 |
| Any missing coordinate | 20,852.294 | 20,857.328 | 2, 8, 14, 25 |

For the upper bound, among all signals consistent with the received data take the midpoint of the possible range in each requested coordinate. Two explanations agree within $2\eta$ after removing their error positions. Inverting the remaining square matrix bounds the diameter. For the matching lower bound choose opposite signals with surviving readings $\pm\eta$ times the sign pattern of a worst inverse row, report zero there, and split the four disputed readings into two possible fault sets. This is the signed-model argument used in Gnomon's two-error iWSP work. The least-residual demonstration does not implement this minimax rule.

For each survivor matrix $A$ the checker proposes an approximate inverse $W$, then evaluates $\rho=\|I-WA\|_\infty<1$ with checked integer arithmetic. The inverse norm is between $\|W\|_\infty/(1+\rho)$ and $\|W\|_\infty/(1-\rho)$. For an individual row the deviation from its proposed row is bounded by the row residual times the global upper bound. At $\eta=10^{-7}$ the best achievable worst error for moment 123 is about $0.001593$. Extra redundancy is worth considering when accuracy dominates cost.

## 3. A legal test on edge decks

For a small example take a path of three edges on four vertices. Removing either end edge leaves a two-edge path and an isolated vertex. Removing the middle edge leaves two disjoint edges. The deck records both kinds of card with counts 2 and 1. A graph type groups all graphs that agree after renaming the vertices.

Fix the vertex count $n$ and edge count $m$. All graphs are simple and undirected, and isolated vertices are retained in every card. Let $D_{y,G}$ count deletions of one edge of $G$ giving card type $y$. A linear combination of columns describes a signed mixture of graph types. A **linear card score** is a sum of one fixed function evaluated separately on each card. The observable functions of one graph of this form are exactly the row span of $D$.

There are two different ways to use a gate.

**Before deletion.** Write $A_{ij}=1$ if vertices $i,j$ are joined and zero otherwise. An ordered injective placement assigns distinct vertices to named positions. A product of the corresponding edge indicators is one exactly when all those edges are present.

For a sum over ordered injective placements of a product of $r<m$ distinct adjacency indicators, sum the same statistic on every card and divide by $m-r$. Each successful placement survives exactly that many deletions. A polynomial built from such products is legal term by term, with multiplicities reduced using $A_{ij}^2=A_{ij}$.

For example, on an ordered triple consider the signs $x_i=2A_i-1$ on its three possible edges. The six-cycle and two disjoint triangles have identical averaged moments through degree two. Their cubic moments are $1/5$ and $1$. Multiplying $\operatorname{SiLU}(x_3)$ by $x_1x_2$ separates them by $2/5$ since twice the gate equals $x_3+\tanh(1/2)$. The preceding expansion certifies this measurement from their edge decks. All 168 triple Walsh averages across all 21 six-edge graph types on six vertices agree with the card formula.

**After forming one deck, before mixing graphs.** A multiplier computed from a single deck can multiply any statistic of that same deck. When aggregating many graphs, that product must be computed while the cards are still grouped by parent. Two pooled totals alone generally do not determine the average of their products.

### One tree bit resolves the six missing dimensions

At $n=m=6$, the $15\times21$ card matrix has rank 15. All 21 columns are different. Individual graphs can therefore be distinguished in this finite case, while signed mixtures can have identical average decks.

Let $T$ be the six-vertex tree with edge set $\{02,04,05,12,13\}$. It has three arms of lengths $1,1,3$. Set $b(G)=1$ when $T$ occurs as an edge card of $G$, and zero otherwise. With $y=D_{T,G}$ one can compute this bit as $y-(y-1)_+$.

Split the columns of $D$ by the bit. The two parts have sizes 14 and 7, and ranks 14 and 7. Consequently the stack of $D$ and $D\operatorname{diag}(b)$ has rank 21. Subtracting the lower block from the upper separates the two column groups into independent blocks. In general a binary multiplier works exactly when both of these restrictions have independent columns.

**Six new scalars suffice and are necessary.** Use the averages of $b(G)D_{j,G}$ for card masks $j=47,61,107,110,121,617$. Together with the original 15 averages these give an invertible 21-by-21 matrix. One can also use the raw count $y$ as the multiplier, in which case replace the last mask by 122. All 21 graph indicators are thus quadratic polynomials or simpler in the original card counts on this slice. Exactly two of the 15 single-card choices work as a presence bit, and the same two work as raw counts.

Masks use edges of vertices 0 through 5 in lexicographic order starting at the low bit. Canonicalize by minimizing the integer over vertex permutations. The tree mask is 122. The script deck.py builds the matrix directly, tries every card, and verifies both inverses exactly.

### Why a linear card score can fail

The following multisets of graph masks have identical unions of cards. Each side contains 15 graphs.

| Positive side, mask × multiplicity | Negative side, mask × multiplicity |
|---|---|
| 123 × 6, 238 × 1, 246 × 3, 615 × 1, 655 × 3, 5905 × 1 | 111 × 6, 126 × 3, 633 × 6 |

Only the positive side contains the four-clique plus two isolates, mask 615. Its indicator cannot be a linear card score. This is a relation among mixtures. It supplies no pair of nonisomorphic graphs with equal decks.

## 4. Exactly when the clique test needs a nonlinear readout

A **clique** $K_k$ has an edge between every pair of its $k$ vertices. An isolate is a vertex with no incident edge. A linear score adds one fixed score per card. Allowing degree two also lets us multiply two card counts from the same deck. Does that extra operation ever buy us something we can prove we need?

Let $k\ge4$, $n\ge k$, $m=\binom{k}{2}$, $N=\binom n2$. Consider all $m$-edge graphs on $n$ vertices. Let $f$ indicate $K_k$ together with $n-k$ isolated vertices. Define its deck degree to be the least total degree of a real polynomial in the unlabelled card counts that equals $f$ on this slice.

**Theorem.**

| Condition | Deck degree of $f$ |
|---|---:|
| $n=k$ | 0 |
| $n>k$ and $N<2m$ | 1 |
| $N\ge2m$ | 2 |

In the last regime a single ReLU is enough.

**Upper bound.** Let $y$ count cards isomorphic to $K_k$ with one edge removed, padded with isolates. On the target graph $y=m$. If a different graph has such a card, its extra edge must touch a vertex outside that card's $k$-vertex core. If a core edge is deleted instead, every core vertex still has degree at least $k-3\ge1$ within the core, and the outside endpoint is still present. This cannot be a second such card. Hence on all other graphs $y\in\{0,1\}$. Therefore

$$
f=\frac{y(y-1)}{m(m-1)}=\frac{(y-1)_+}{m-1}.
$$

The degree-zero case is immediate, and for $n>k$ there is a nontarget obtained by moving one clique edge to a new vertex.

**Dense case.** On labelled $r$-edge subsets of the $N$ potential edges, let $D_r$ sum over one-edge deletions on basis vectors, and let $U_r=D_{r+1}^{\mathsf T}$. Counting the two orders of removing and adding an edge gives

$$
D_{m+1}U_m-U_{m-1}D_m=(N-2m)I .
$$

Off-diagonal exchanges cancel. If $D_m v=0$, then $\|U_m v\|^2=(N-2m)\|v\|^2$, forcing $v=0$ when $N<2m$. Thus every labelled function has a linear representation by labelled card scores. For the invariant $f$, average the coefficients over vertex permutations to obtain an unlabelled card score. This is the classical high-density inclusion-matrix argument. See [Babai and Frankl, Chapter 8, Section 8.1](https://people.cs.uchicago.edu/~laci/babai-frankl-book2022.pdf#page=187) for the reconstruction background.

**Sparse case.** We construct a signed family of graphs whose combined cards cancel and whose signed $f$-sum is one. It also has total mass zero, ruling out an affine formula.

Start with a fixed clique core of $k$ vertices. Use $t=\min(n-k,k-1)$ outside vertices, leaving all others isolated. We have $2\le t\le k-1$ and $\binom{k+t}2\ge2m$. Indeed, one extra vertex is insufficient when $k\ge4$, while $k-1$ extra vertices suffice. Among these $k+t$ vertices there are

$$
B=\binom{k+t}2-m=kt+\binom t2\ge m
$$

potential edges outside the core edge set. Choose a uniformly random injection pairing the $m$ core edges with distinct alternatives from those $B$ edges. Select one edge of each pair, and give the selection sign $(-1)^r$ when $r$ alternatives are used. Each labelled deletion cancels with the selection switched in its deleted pair. Cancellation survives passage to unlabelled cards.

It remains to make the original clique the only clique selection. A different candidate clique using $j$ outside vertices replaces $r=m-\binom{k-j}2$ original edges. The $r$ specific removed edges must be paired onto exactly the $r$ specific new edges. This has probability $1/\binom Br$. For $1\le j\le t$,

$$
r\ge k-1\ge t,\qquad B-r\ge B-m+\binom{k-t}2=t^2\ge t.
$$

Thus $\binom Br\ge\binom Bt$. The union bound gives

$$
\Pr[\text{any other clique selection}]
\le\frac{\binom{k+t}t-1}{\binom Bt}<1,
$$

since $B\ge k+t$. Some pairing therefore has no other clique selection. Its signed sum detects $f$, completing the lower bound including the boundary $N=2m$.

For $k=4,n=6$ one such pairing is $01\leftrightarrow04$, $02\leftrightarrow05$, $03\leftrightarrow14$, $12\leftrightarrow15$, $13\leftrightarrow24$, $23\leftrightarrow25$. The companion checker verifies all 64 selections.

### What this says about reconstruction

The theorem prices the readout of one invariant. The finite tree experiment prices recovery of a whole distribution on one slice. Neither proves the edge reconstruction conjecture. A useful next test is to search for a partition of graph types into sets of independent deck columns that is describable by a few cheap card predicates. The description cost matters because computing the predicates by a full graph lookup would assume much of the desired conclusion.

## 5. Replay and use

All filenames in this section refer to the companion archive. From its extracted directory run the following with Python 3.10 or later, without optimization flags.

~~~sh
python legal.py example.json
python test_legal.py
python verify.py
python deck.py
python demo.py
python margin.py
~~~

The first four commands need only the standard library. The final two use NumPy. The logs record the reference run. Timing and floating-point differences are expected.

**Design a new test.** In example.json, base contains the trusted matrix, observation contains rows that may be linearly combined within a family, and masks contains legal multiplier vectors. The input width is n. Use integers or quoted rational numbers. The solver reports the base nullity, optimal counts, a partition lower bound and the residual at the requested counts. In the example three protected families cost nine readings. Counts 3, 3, 2 leave the third family exposed, with private direction $(0,0,-1,1)$. If the full catalog is deficient, the returned invisible input is a signed witness against every allocation.

For an arbitrary list of row spaces, use keys m and families instead, with one matrix per family acting on the $m$ unresolved coordinates. The private_dimensions array is indexed by subset masks, bit zero for family zero. A positive residual identifies a subspace that cannot be protected by the requested counts. The private basis before the surviving measurements in that cut need not itself be the final surviving vector.

For a small fixed bank, use m and rows with the same errors and erasures fields. The solver enumerates deletions and returns two explicit histories that could give identical readings, or null when protected. For 30 rows use the faster dedicated determinant checker. General allocation is exponential in the number of families. For redundant catalogs the supplementary integer search can also be expensive.

**Proof boundary.** Price.lean proves supermodularity of the private dimensions, the equivalence between the pointwise deletion cuts and enlarged demands, and the exact partition pricing theorem for an essential catalog. It uses Lean 4.33.0 and mathlib revision db584cd6d46c92f209a44c0f1c829460d327499d. The two printed theorems use only propext, Classical.choice and Quot.sound. The rank-selection proof through Rado's theorem, the error interpretation, the graph theorem and the incidence enumeration are separate written or computational arguments. To check the Lean file, use the pinned [Lake project](https://github.com/LocalSymmetry/gnomon-public/tree/ed90ad71dc1274fc8c862daad29dc3689eb89816/preprints/invisible-tensors) with its dependencies and cache installed, and run `lake env lean` on the absolute path to Price.lean.

**Design versus verification.** The multipliers and directions were selected by a finite search. After selection the published bank is specified completely by its integers. Its recovery and cost claims depend on the independent rank and incidence checks, with no assumption that the search found the best conditioning. The noise intervals concern arbitrary signed targets with exact trusted coefficients. The demonstrations make no empirical claim about a trained network.
