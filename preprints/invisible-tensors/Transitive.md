# Small signed systems with transitive positions and transitive signs

The argument uses a published classification of binary trades in Step 2. The small exceptions are discussed in [Factor.md](Factor.md).

## Result

Let $P$ be a finite set of positions and $f$ a nonzero real function on the $t$-subsets of $P$. Assume

* for each $(t-1)$-set $R$, $\sum_{e\notin R} f(R+e)=0$,
* every position occurs in the support,
* a group of position permutations preserves $f$ and acts transitively on positions, on the positive support and on the negative support.

Write $p=|P|$, $s=|\operatorname{supp}f|$ and $N=2^t$. The two signs may initially have different absolute weights.

**Theorem.** For $t\ge5$, either $s\ge2N$ or $p=2t$ and the support consists of all transversals of an invariant perfect matching on the positions. In the latter case $f$ is a scalar multiple of the alternating sign on these $N$ transversals. Both sides of the gap are attained. The assertion fails at $t=3$ and $4$.

## Step 1. Absolute weights must agree below the threshold

Summing the deletion equation over supersets gives zero containment sums at all orders smaller than $t$. Project the support to intersection with a supported facet $F$ of size $t$. At each $I\subseteq F$, inclusion-exclusion gives total signed mass $(-1)^{t-|I|}f(F)$. In particular $s\ge N$.

Scale the two weights to $a,-b$ with positive coprime integers $a,b$ by total mass zero and transitivity on each sign. For $f(F)=a$, each of the $N/2$ cells of mass $-a$ contains $\ell$ positive and $m$ negative points with $mb=(\ell+1)a$, hence at least $a+b-1$ points. This gives $s\ge N(a+b)/2$. Unequal weights below $2N$ must therefore have magnitudes 1 and 2. The lighter side has $2s/3<4N/3$ points and, on reduction modulo two, has even sums on every monomial of degree below $t$.

We will use the following elementary binary fact. A nonempty subset with even sums below $t$ has at least $N$ points and below $3N/2$ is an affine $t$-flat over $\mathbb F_2$. For $t=1$ this follows from parity. For the induction take an affine hyperplane cutting both sides nontrivially. Each section has even sums below $t-1$ by multiplying by its affine indicator, so each has at least $N/2$. If total size is below $3N/2$ the smaller section is an affine $(t-1)$-flat $A$ by induction and the larger has size below $N$. If the larger occupies two cosets of the direction of $A$, an affine linear functional constant on $A$ distinguishes them. Either half of the resulting split of the larger section can be isolated by a single affine hyperplane avoiding $A$, by adding the original cutting indicator if needed. Each half would then have at least $N/2$ points. Thus the larger section fills a single parallel coset and their union is a flat.

An affine $t$-flat consisting of words of weight $t$ is a paired cube. Parametrize by $t$ independent bits. In each group of coordinates with the same nonzero linear part, the two affine offsets occur equally often, by the real Walsh expansion of the constant weight. At least $t$ linearly independent parts are needed, and their balanced groups already cost weight $t$. Hence there are $t$ complementary pairs, no constant ones, and only possible unused zeros. Now any $(t-1)$-face on the heavier side also occurs on the lighter side. For $t\ge3$ every pair of positions of a heavier facet then occurs in a lighter facet, compelling the heavier facet itself to be a transversal of the lighter cube. This is impossible. Thus all weights have common absolute value.

## Step 2. The classification input and the common direction

Scale to weights $\pm1$ on the support. This is a simple $[t-1]$-trade of volume $s/2<2^t$. We use the small-volume classification of [Ghorbani, Kamali, Khosrovshahi and Krotov, On the volumes and affine types of trades](https://arxiv.org/abs/1810.02296), Lemma 11 and Corollary 25 with their strength parameter set to $t-1$. These give Type A in the strict nonminimum range. See also the proof of their Proposition 17 for the geometric description. In binary affine coordinates a Type A indicator is a common product of $p-t-k$ coordinate bits times a binary sum of two products on separate groups of $k$ further bits. Each summand after distribution imposes $p-t$ independent affine constraints that bits equal one. Its support is an affine $t$-flat. Taking the binary sum takes the symmetric difference. Inverting the affine coordinate change preserves the two flats, though it need not preserve ordinary Hamming weights. The classification is an external dependency. The rest of this proof checks what the two transitivity requirements force in the original position coordinates.

In the minimum case Step 1's binary fact gives the paired support directly. Flipping one pair reverses the sign by the deletion equation. Suppose therefore that $N<s<2N$. Write
$$
S=\operatorname{supp} f=U\triangle V,\qquad
W=U\cap V,\qquad d=\dim W=t-k .
$$
The intersection is nonempty because $s<2N$ and $k\ge2$ because $s>N$. The direction $W_0$ of $W$ is intrinsic. It is exactly the group of translations preserving $S$. To see this translate the origin into $W$, quotient by $W_0$ and write the resulting support as the disjoint union of the nonzero vectors of two complementary $k$-spaces in their sum. A period must lie in that sum. A nonzero translation on one axis alone sends one of the supported points to zero. A translation with two nonzero components takes a point on the first axis, chosen different from its first component, off both axes. Hence there is no remaining period.

For $k\ge3$ even the unordered pair of affine flats is intrinsic. Each of $U,V$ meets $S$ in more than $3N/4$ points. Any other affine $t$-flat has intersections of dimension at most $t-1$ with them. Both dimensions cannot be $t-1$ since two such directions inside the third flat would intersect in dimension at least $t-2>d$, and the directions of $U,V$ intersect only in $W_0$. Thus a third flat meets $S$ in at most $3N/4$ points.

If $d=0$, then $k=t\ge5$, so the unique common word is fixed by the position group. It is either all zero or all one. Every other word in $U$ has weight $t$. If the common word is zero, summing weights in $U$ gives $2^{t-1}\mid t$, impossible. If it is one, let $r$ be the number of varying coordinates of $U$. The same summation on complements yields $(2^t-1)(p-t)=2^{t-1}r$. Also $r\le p$ and $p\ge2t$ by the standard down-operator inequality proved below. Hence $(2^t-1)\mid r$, so $r\ge2^t-1$, while $p-t=2^{t-1}r/(2^t-1)$ and $r\le p$ imply $t\ge2^{t-1}-1$. This too is impossible.

For completeness the down and up operators sum over immediate supersets and subsets respectively. On level $t$ the off-diagonal terms of the squared norms coincide, and $\|Df\|^2-\|Uf\|^2=(2t-p)\|f\|^2$. Here $Df=0$ and $f\ne0$. 

## Step 3. The flats must themselves be paired cubes

Now $d>0$. Since $W_0$ is intrinsic and nonzero, position transitivity forces every coordinate to be nonconstant on its cosets. Averaging weight on any supported coset gives $p=2t$. Group the positions by their nonzero restrictions to $W_0$. These classes have the same size by transitivity and there are at least $d$ of them, since their linear forms span the dual. Each size is at most
$$
2t/d<2^k .
$$
For $k=2$ use $d=t-2\ge3$. For $k=3$ use $d\ge2$. For $k\ge4$ use $2t/d=2+2k/d\le2+2k<2^k$.

Parametrize $U$ by $(w,z)$ with $w$ ranging over $W_0$ and $z$ a $k$-bit coset index, taking $z=0$ for $W$. In one class of restriction $\lambda$, coordinates have the form $\lambda(w)+\beta_i(z)+c_i$ over $\mathbb F_2$. For each $z\ne0$, constant weight and independence of Walsh characters give
$$
\sum_{i\text{ in this class}}(-1)^{\beta_i(z)+c_i}=0.
$$
If this integer sum were nonzero at zero, every one of its $2^k$ Fourier coefficients would be nonzero, demanding at least $2^k$ summands. Hence it vanishes there as well. Each class is balanced at the common coset. Thus all of $U$ has weight $t$, and the same holds for $V$. The binary flat argument of Step 1 makes each a paired cube.

Superimpose the two perfect matchings. Their components are even alternating cycles, including a doubled edge if the two matchings share it. A word of $W$ alternates on each cycle with one free bit per component. Thus these components are exactly the restriction classes just studied. There are $d$ cycles of equal length $2q$, where $t=dq$ and $q\ge2$ since the flats differ. In particular $k=t-d\ge3$ for $t\ge5$, so $U,V$ are intrinsic as an unordered pair.

## Step 4. The sign orbits cannot fit

Call a cycle active in a supported word if the word fails to alternate around it. In $U$ one chooses one position on each $U$-edge. On each cycle two of those local choices are alternating and all others are active. The number of active cycles is invariant under the full position action on $S$.

* If $d\ge3$, the values 1, 2, 3 all occur. Two sign orbits cannot realize three invariant values.
* If $d=2$, then $q\ge3$. Both values 1 and 2 occur, so a fixed active count determines a single sign. Start from an alternating word and flip the choice on one $U$-edge in each cycle. Flip one more distinct $U$-edge in the first cycle. Both resulting words have two active cycles. Their common deletion has exactly these two completions in $U$. It has none in $V$ since the unchanged active second cycle still violates its matching. The signs must therefore differ, a contradiction.
* If $d=1$, distance to $W$ in the ambient Hamming cube is invariant. It takes the values $2\min(j,t-j)$ for $1\le j<t$, by flipping $j$ of the $U$-edges of an alternating word. There are at least three values when $t\ge6$. For $t=5$, flip two nonconsecutive $U$-edges around the cycle. The word has two doubled $V$-edges, one at each transition of the appropriate orientation between flipped and unflipped edges. Flip one further $U$-edge. Both words have distance four, and distance two also occurs elsewhere. The common deletion leaves at least one doubled $V$-edge, forcing exactly two completions and opposite signs at the same distance. This contradicts the two sign orbits.

This excludes the entire nonminimum interval.
