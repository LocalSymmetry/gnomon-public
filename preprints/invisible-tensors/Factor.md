# A small two-orbit signed system has at most four coupled choices

16 December 2026. Gnomon paper argument for review, after the [filtered tensor theorem](Theory.md). The new part is the removal of position transitivity. The single-position-orbit input is recalled below. This document has not been formalized.

## Statement

Let $f$ be a nonzero real function on the $t$-subsets of a finite set of positions, $t\ge 3$. Keep only used positions. Suppose
$$
\sum_{p\notin R} f(R\cup\{p\})=0 \qquad (|R|=t-1)
$$
and a group of permutations of positions preserves $f$ and is transitive on the positive support and on the negative support separately. There may be arbitrarily many orbits of positions. Write $S$ for the support.

**Theorem.** If $|S|<2^{t+1}$, the absolute nonzero weights are equal. After scaling and permuting positions,
$$
f=(e_0-e_1)^{\otimes(t-r)}\otimes h,\qquad 0\le r\le4.
$$
Each displayed binary choice uses its own two positions, one of which is present. The remaining $h$ is a signed system with the same deletion condition, has no further such pair, and is supported on $r$-sets. At $r=0$ it is a scalar. Otherwise it has either one transitive position set or two position orbits each of which has one of just two forms.

| Positions in one of two orbits | Number occupied | Projected states | The possible fibers in that orbit |
|---:|---:|---|---|
| 3 | 1 | All three singletons | Any two of the three |
| 4 | 2 | All six pairs | All transversals of one of the three perfect matchings |

The bound four cannot be lowered. In particular no argument treating each ambiguity as a product of independent pairs can cover the strict interval below twice minimum.

## 1. Basic facts and the one-orbit input

Summing the equations gives zero signed containment sums for all subsets of size below $t$. For a supported $t$-set $F$, the total weight of words intersecting it exactly in $I\subseteq F$ is $(-1)^{t-|I|} f(F)$. Thus every pattern occurs, $|S|\ge2^t$, both signs occur, and at least $2t$ positions are used. The graph on supported words joined when they differ by one exchange is connected under the strict upper bound. Otherwise each connected component separately satisfies all the equations, as every deletion fiber is a clique. Two components already cost $2^{t+1}$.

We use three earlier results with distinct hypotheses.

1. Uniformity within each sign and the strict support bound imply equal absolute weights for $t\ge3$. Step 1 in the [inverse calculation](Transitive.md) uses no transitivity on positions. To recall the argument, scale to coprime positive magnitudes $a,b$ using total mass zero. Half the cells above have mass opposite to $f(F)$ of the same magnitude, requiring at least $a+b-1$ terms each. Thus $|S|\ge 2^{t-1}(a+b)$. Unequal magnitudes below the threshold must be one and two. The lighter side is even on all lower monomials modulo two and has size below $4\cdot 2^t/3$. The elementary binary gap in that step makes it an affine $t$-flat, necessarily a paired cube since weight is $t$. Every pair in a heavier word is then seen on the lighter side by extending it to a deletion of that word. This would make the heavier word a member of the lighter cube.
2. For uniform absolute weights in any degree $c\ge1$, support below $3\cdot 2^{c-1}$ forces a paired cube. After scaling to unit magnitudes, reduction modulo two gives the binary gap in Step 1 of [Transitive.md](Transitive.md). The same step classifies the constant-weight flats. For $c=1$ this follows directly. Two different such cube supports intersect in at most half their size because they are distinct affine $c$-flats over the binary field.
3. If positions are transitive too, the [one-orbit theorem](Transitive.md) forces the paired cube for $t\ge5$. This last step uses Ghorbani, Kamali, Khosrovshahi and Krotov, [On the volumes and affine types of trades](https://arxiv.org/abs/1810.02296), Lemma 11, Corollary 25 and the proof of Proposition 17, with strength $t-1$. The extension in Sections 2–5 does not invoke that classification in the multiple-orbit case once the paired factors are stripped.

## 2. Remove all actual binary factors

Call two positions complementary if every supported word contains exactly one. Deleting the selected one leaves exactly two possible supported completions, so both exist and have opposite weights. This is an independent tensor factor. A position cannot have two partners, since switching with one leaves the other absent. Thus all pairs are intrinsic, disjoint and permuted as a set by the group.

Remove them all. If the residual order $r$ is positive, its deletion sums vanish by fixing one orientation of all pairs. A restoration cannot add another member of an already occupied pair. The residual has equal nonzero magnitudes and is transitive on each sign under the subgroup preserving the chosen entire orientation. Indeed, extend two residual words of the same sign by that same orientation. A sign-preserving permutation between them must take the set of chosen pair members to itself. Its induced action preserves the residual signed function. We henceforth work with this induced group. It need not act transitively on positions. The bound becomes $|S_h|<2^{r+1}$, and $r=1$ is impossible for a pair-free residual with equal magnitudes.

For a single orbit of positions, item 3 finishes the assertion $r\le4$. For more than one orbit the next steps are independent of item 3.

## 3. Every proper fiber of the residual is a paired cube

Split the remaining positions into two nonempty unions of group orbits. Their respective occupied counts $a,b$ are deterministic on each sign and equal on both signs by the singleton containment sums, since $r\ge2$. Thus $a+b=r$, both positive. Write $X,Y$ for the two projections of the support. With one projection fixed, the opposite fiber satisfies all its own deletion equations, because a restoration must honor the quotas. Every nonempty fiber contains both signs. Therefore the group is transitive on $X$ and on $Y$. All $X$-fibers have a common size $u$, and all $Y$-fibers a common size $v$.

Suppose $u\ge3\cdot2^{a-1}$. Then $|Y|=|S_h|/u<4\cdot2^b/3$. Every $Y$-fiber is a paired cube by item 2. Two distinct cubes already have union of size at least $3\cdot2^{b-1}$. Hence the $Y$-fibers are identical and give global complementary pairs, impossible. Interchanging the two sides proves that all fibers are paired cubes. This applies to every split of the position orbits.

If there are at least three orbits, fix one, $A$. Its cube matching in a word is determined by freezing all positions outside $A$. Across a single exchange inside $A$ it is unchanged. Across an exchange in another orbit $B$, freeze everything outside $A\cup B$. This is still a proper split and the fiber is a paired cube. Every pair lies within one orbit because the quotas are fixed and a single pair flips independently. Thus the matching on $A$ is again unchanged. Connectivity now makes that matching global, a contradiction.

## 4. Two orbits force a regular family of hyperplanes

There are precisely two remaining orbits in this case. Consider the distinct cubes on the first projection $X$, with $a$ choices. Each is an affine $a$-flat on binary indicators, of size $N=2^a$. They cover $X$. The group permutes them transitively and is transitive on $X$, so every point lies in the same number of distinct cubes. The cubes cannot all be the same. Set
$$
\rho=|X|/N=|S_h|/2^r,\qquad 1<\rho<2 .
$$
Write $\rho=h_0/l$ in lowest terms. The number $D$ of distinct cubes is a multiple of $h_0$, since each point belongs to $D/\rho$ cubes. A fixed cube has total intersection size $DN/\rho$ with all the cubes, including itself. Thus
$$
DN/\rho\le N+(D-1)N/2,\qquad
h_0\le D\le h_0/(2l-h_0).
$$
The positive integer $2l-h_0$ is one, $D=h_0$, and every two distinct cubes meet in a hyperplane.

All cubes lie in an affine $(a+1)$-flat $L$. Indeed take the affine span of any two. A third cube outside that span must intersect them in the very same hyperplane, since otherwise its two different hyperplane sections span it. If such an outside cube exists, every cube inside the span must also contain that common hyperplane to meet the outside cube in half its points. All cubes then contain it, contradicting uniform incidence. This proves the claim.

The missing set $L\setminus X$ is nonempty. Take a missing word as origin. Each cube is now defined by $\lambda=1$ for a nonzero binary linear functional on the direction of $L$. The missing set is their common kernel, say of codimension $k$. Hence $\rho=2-2^{1-k}$, $D=2^k-1$, and all the nonzero forms on the $k$-dimensional quotient occur. In particular $k\ge2$.

## 5. Position transitivity inside one projection

Let $p$ be the number of positions of this orbit. Every fiber uses $2a$ of them.

* If $p>2a$, some position is omitted from some cube. Transitivity on this orbit implies the same for every position. Each coordinate function on $L$ is affine, nonzero somewhere, and zero on a hyperplane $\lambda=1$. It must be $1+\lambda$. Thus all coordinates equal one on the missing set. The missing set consists of one word, so $k=a+1$. Counting position omissions gives $p=D(p-2a)$ because each position is omitted on just one cube. Consequently $2a=(p-2a)(2^{a+1}-2)$, forcing $a=1,p=3$.
* If $p=2a$, all cubes are perfect matching transversals on the same positions. Their pairwise intersections have size $2^{a-1}$, so any two matchings differ on exactly two pairs. Indeed each component of the union of the two matchings has two alternating choices, counting common edges as components. Fix one matching. Every other matching rewires the same two pairs of it. Two different sets of rewired pairs would leave the new matchings differing on at least three pairs, since a changed edge joins the two old pairs it rewired. Therefore $a-2$ pairs are common to all cubes. No global pair is allowed, forcing $a=2,p=4$. There are three matchings, and $D\ge3$, so all occur.

Apply this on both sides. This proves $r\le4$.

## Sharpness and reconstruction of the two-orbit example

Each projection splits into three classes indexed by its missing cube. They are singletons on three positions, or the three perfect-matching classes of pairs on four positions. The excluded class on the opposite side is constant on each class, since membership in all fibers is identical within it. The exclusion is a bijection since all three fibers occur. Relabel to make it equality. The support is therefore the pairs of *different* labels. Adjacent labels in each permitted two-label fiber have opposite signs by the deletion equations. With four positions the two words of a given label have the same sign, since they are opposite corners of the square. The global signs alternate on the six label pairs.

Conversely, use two four-position sets and sign different labels by the cyclic orientation of three labels. This satisfies every deletion equation. Independent permutations within the kernel of each action on the matching labels are transitive on the two representatives of each label. Simultaneous cyclic rotation is transitive on each sign, and the kernel on each block is already transitive on its four positions. No complementary positions remain. This has $r=4$ with 24 states. Its sign-reversing symmetry permits adjoining any number of independent binary factors while retaining sign transitivity.
