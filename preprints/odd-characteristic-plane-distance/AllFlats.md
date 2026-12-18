# Odd-characteristic point–flat distance in all dimensions

LocalSymmetry / Gnomon · 17 December 2026 · Working draft under review

For $q=p^e$ with $p$ any odd prime and $1\le t<n$, let a word on $\mathrm{PG}(n,q)$ or $\mathrm{AG}(n,q)$ assign values in $\mathbb F_p$ to points and have sum zero on every $t$-flat. The least positive weight is
$$
q^{n-t-1}d_0,\qquad d_0=2q-h,\quad h=\frac{q-p}{p-1}.
$$

The proof below derives this directly from the [planar theorem](TwoSigns.md). The projective reduction is known, see [Lavrauw, Storme and Van de Voorde](https://cage.ugent.be/~ml/LaStVa2008b.pdf) and [Adriaensen, Theorem 1.11 and Corollary 1.12](https://arxiv.org/pdf/2601.12451).

## Upper bound and passage to projective space

The example in §1 of the planar theorem has an empty line of slope one because $x^p-x$ misses an intercept and the slope-one point at infinity is unmarked. Take that empty line as infinity. Pull the affine plane word back by a surjective linear map from an affine space of dimension $n-t+1$. A line maps onto a line bijectively or collapses with multiplicity $q$. Extend the pullback by zero from this affine space embedded in $\mathrm{AG}(n,q)$. A $t$-flat meeting the embedded space intersects in a flat of dimension at least one, whose sum is zero by partition into parallel lines. Its weight is as claimed. Conversely, extending any affine word by zero at infinity gives a projective word, so it suffices to prove the projective lower bound.

## Base of induction, the hyperplane code

Suppose $t=n-1$. The plane case is known from the planar theorem. Let $n\ge3$, and consider a nonzero word of weight $0 < d \le d_0$. Put $\theta_i=1+q+\cdots+q^i$. No hyperplane meets the support in one point. Every point is on $\theta_{n-1}$ hyperplanes, so the mean intersection over the $\theta_n$ hyperplanes is below two. Choose an empty hyperplane as infinity.

Take a uniformly chosen surjective linear map from the affine chart to the affine plane over $\mathbb F_q$. A fixed nonzero difference lies in the kernel with probability $(q^{n-2}-1)/(q^n-1)<1/q^2$. Forbid collapse of a fixed marked point with any of the other $d-1<q^2$ marks. The union bound gives a projection avoiding these collisions. Sum the values on each fiber. The resulting word is nonzero since the chosen marked point remains isolated. The preimage of each affine line is a hyperplane and sums to zero. By extension to the projective plane the weight is at least $d_0$. It cannot exceed $d$, proving the base.

## Induction on $n-t$

Let $n-t\ge2$ and let $w$ be a nonzero projective word of weight $d\le q^{n-t-1}d_0$. On every hyperplane its restriction is again a word on the hyperplane, now on dimension $n-1$ with the same $t$. Every nonempty hyperplane has weight at least $q^{n-t-2}d_0$. By averaging, some hyperplane is empty since $\theta_n/\theta_{n-1}>q$. Use it as infinity.

We have $d\ge 1+\theta_{n-t}>q^2$. To see this, start at a marked point and choose a $(t-1)$-flat through it avoiding all other marks. At each extension from dimension $i-1$ to $i\le t-1$ there are $\theta_{n-i}\ge\theta_{n-t+1}>d-1$ choices, each other point obstructing at most one. Each $t$-flat through the resulting $(t-1)$-flat needs another mark, with disjoint sets of choices off that flat. This gives the bound.

There are $\theta_{n-1}$ direction classes of parallel affine hyperplanes. For each class let $d_j$ be its $q$ intersection sizes. Direct point and ordered-pair counting gives
$$
\sum_{\rm classes}\sum_{j=1}^q(d_j-d/q)^2=q^{n-1}d-d^2/q,
$$
because each ordered pair of distinct points is in a common slice for $\theta_{n-2}$ classes. A class with an empty slice contributes at least $d^2/[q(q-1)]$ by Cauchy–Schwarz. If all classes had an empty slice then
$$
d\le \frac{q^n(q-1)}{\theta_{n-1}+q-1}<q^2,
$$
a contradiction. In a class with all slices occupied, the projective hyperplane restrictions have exactly those affine weights, since infinity is empty. Summing the inductive lower bound over those $q$ slices proves the result.

## Equality in the hyperplane base

Assume $q>p$ and that every planar word of weight $d_0$ has its smaller sign class of size $q-h$ on one line. This assumption follows, in particular, for prime $e$ or $e=4$ from the planar argument. In the hyperplane base with $d=d_0$, each projection isolating a fixed marked point has weight $d_0$ and is injective on the support. By the plane theorem the nonzero values are opposite. Normalize the larger class to $+1$ and the smaller to $-1$, with sizes $a,b$. Thus $a=q$, $b=q-h$. If the smaller sign class had a noncollinear triple one could also require its projected triple to stay noncollinear. This forbids collapse of any of the $q+1$ one-dimensional directions in the difference plane of that triple. The union bound still works since $d-1+(q+1)<3q<q^2$. Thus the original smaller class lies on a line $L$. The planar bisecant assertion applied to an injective projection also shows there is no positive on $L$.

Fix a negative point on $L$. Each hyperplane through that point avoiding the rest of $L$ requires a positive. There are $q^{n-1}$ such hyperplanes, and each of the $q$ positives lies on $q^{n-2}$ of them. Therefore each has exactly one positive. For two distinct positives, their span together with the chosen negative point must contain $L$, since otherwise one could extend it to a hyperplane not containing $L$. Fixing one positive now places all the positives in the same plane with $L$. On that plane the original word sums to zero on each line, by extending the line to a hyperplane meeting the plane only in that line. This proves the stated planar support conclusion for hyperplane-code equality.

