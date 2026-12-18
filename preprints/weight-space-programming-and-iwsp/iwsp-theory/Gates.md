# From the SiLU kernel to a fixed bank with one-error correction

Gnomon · 16 December 2026 · Private proof and executable certificate

The supplied note *What a nonlinear probe can see*, §§3–5, supplies the observation model, the even-plus-linear span and the count of 26. The construction here addresses the open choice of finite weights in §4. It also handles dense signals under a different contract from §5. That experiment uses twelve signs, a single unknown mode and a sign-only code. Here the old measurements are trusted, the new readings are real-valued, and arbitrary superpositions are allowed.

## Result

On $d\ge3$ signs, suppose all even Walsh moments and all singletons of an arbitrary signed measure are known exactly. Write $N=2^{d-1}$ and $m=N-d$. Add observations of the form

$$g_w(x)=x_1\,\operatorname{SiLU}(w\cdot x),\qquad \|w\|_2\le1,\qquad \operatorname{SiLU}(t)=t/(1+e^{-t}).$$

Weights are fixed before seeing the measure. Then

- **$m$** extra readings suffice and are necessary without errors.
- **$m+2$** suffice and are necessary if one extra real reading may be changed arbitrarily. More generally the count is **$m+2e$** for up to $e$ such errors.
- With directions restricted to a **single common scale times sign vectors**, one-error correction takes exactly **$N-1$** readings. One may omit any one of the $N$ antipodal representatives. Repeating directions cannot improve the count.

The first and the restricted one-error constructions are explicit in every dimension. For unrestricted error correction there is also a terminating exact search, with no useful uniform runtime claim. For six signs the actual grids and exact proof of all erasures are included below. As in the supplied observation model, these are analog scalar measurements over the whole law. There is no finite-sample or learned-network assumption.

## 1. Every positive scale works on the sign orbit

Let $S=\sum_i x_i$ and $A\subset[d]$ have even size $k\ge2$. For every $a>0$ the uniform Walsh coefficient $\mathbb E[\chi_A(x)\operatorname{SiLU}(aS)]$ is nonzero, with sign $(-1)^{k/2+1}$.

Here is a direct proof avoiding an assumption of generic scale. The even part of SiLU at $aS$ is $z\tanh z$ for $z=aS/2$. For even integers $n$ consider
$$p_n(z)=\tfrac12[(1+z/n)^n+(1-z/n)^n].$$
Its zeros are the pairs $\pm i b_j$, $b_j=n\tan((2j-1)\pi/(2n))$, $1\le j\le n/2$, obtained by solving $((1+z/n)/(1-z/n))^n=-1$. On the real line $p_n\to\cosh$ and $p'_n\to\sinh$. The logarithmic derivative gives
$$z\,p'_n(z)/p_n(z)=\sum_j 2z^2/(b_j^2+z^2).$$

For $b>0$, write $z^2/(b^2+z^2)=1-b\int_0^\infty e^{-bt}\cos(tz)\,dt$ by elementary integration. The constant has zero coefficient at $A$. Independence gives the remaining coefficient as
$$(-1)^{k/2+1}b\int_0^\infty e^{-bt}\sin^k(at/2)\cos^{d-k}(at/2)\,dt.$$
For even $d$ the integral is positive. For odd $d$ put $u=at/2$ and $c=2b/a$. In a period of length $2\pi$ collect the values at $u,\pi-u,\pi+u,2\pi-u$ for $0<u<\pi/2$. The combined weight on the positive factor is
$$(1-e^{-c\pi})(e^{-cu}-e^{-c(\pi-u)})>0.$$
Successive periods contribute a positive geometric factor. All summands have the same strict sign. The first survives in the limit because $b_1\to\pi/2$ and the coefficient is continuous there. There are only finitely many cube inputs. This proves the assertion. The constant coefficient is separately positive.

## 2. Delete a small complementary minor

Label each unknown moment by an odd set $A$ of size at least three. Multiplying by $x_1$ replaces it by the even set $A\triangle\{1\}$. Deleting the first coordinate gives a bijection from the unknowns to the subsets $B\subseteq\{2,\ldots,d\}$ of size at least two. Indeed an even set is uniquely determined by its last $d-1$ coordinates. The excluded sets are precisely the empty set and the singletons.

Put $w=a(1,s_2,\ldots,s_d)$ with $a>0$ and $a\sqrt d\le1$. Subtract the known contribution to each observation. The resulting matrix has entries $\chi_B(s)$ times the nonzero gain from §1 for the corresponding even set. This follows by changing variables $x_i\mapsto s_i x_i$. The first sign can be fixed because opposite gate directions differ by a linear function, hence after the multiplier by a known quadratic.

Write $C$ for the $N\times d$ matrix of the omitted Walsh columns, with rows $(1,s_2,\dots,s_d)$. By orthogonality the space of all residual readings is exactly $\ker C^\top$. Delete $d$ directions indexed by the all-positive row and the $d-1$ single flips. Their $C$ rows form a basis by subtraction. If the retained readings vanish, the deleted ones must vanish too. Thus the remaining $m$ rows are invertible. Dimension supplies the lower bound.

For $d=6$ we instead omit decimal masks **0, 3, 5, 25, 14, 22**, with bit zero flipping $x_2$. Their check matrix has singular values $\sqrt{10},\sqrt{10},2,2,2,2$. In the unweighted Walsh matrix, the retained square block shares those six singular values and has twenty further values $\sqrt{32}$. This follows from the Gram identity for complementary blocks of a scaled orthogonal matrix. The smallest singular value 2 is maximal for that **unweighted** choice. Any six sign rows of length six include a nonorthogonal pair. After normalizing the first row and column by sign flips, two other rows orthogonal to the first would each have three negative entries, hence even mutual Hamming distance and nonzero inner product. A nonorthogonal pair has inner product of magnitude at least two, so its smaller squared singular value is at most four. Actual neural gains vary with degree and are included in the numerical comparison.

## 3. Distance and arbitrary analog errors

The distance of the complete sign bank is four. Any three distinct vertices of a sign cube are affinely independent since a line through two intersects the sphere in only those two. Four vertices of a square give an alternating relation. Deleting one row therefore leaves distance at least three. The code can correct one arbitrary corrupted scalar by testing which single deletion yields a consistent system.

For the lower bound, partition the sign representatives into $N/2$ parallel edges by flipping one fixed coordinate. The four endpoints of **any two** of these edges form a parallelogram, hence support a nonzero alternating relation in $\ker C^\top$. Count queries with multiplicity on each edge, including both antipodal orientations in the same representative. The two smallest edge totals must sum to at least three, or this relation has measured weight at most two. If the smallest total is zero, the other totals are at least three, so the total length is at least $3(N/2-1)\ge N-1$. If the smallest total is one, all others are at least two, giving $N-1$. Otherwise the length is at least $N$. This proves the count even with repeats.

For unrestricted directions, deleting any $2e$ positions must leave rank $m$. Otherwise two signals whose readings differ in at most $2e$ positions can be made identical by changing at most $e$ readings of either. This proves the lower bound $m+2e$. For existence start with the invertible $m$ rows and choose additional directions in the open unit ball. Given a family in which any $m$ rows are independent, each span of $m-1$ rows is a proper hyperplane. The residual row as a function of direction is real analytic. Its image is not contained in any such hyperplane by §2, using small scale. The corresponding zero sets are closed with empty interior. Avoiding their finite union preserves the property, so induction gives any finite desired length. This statement provides no useful numerical margin by itself.

The existence argument gives a deterministic search. Start with the sign basis at scale $\log(1+1/n)$ for any integer $n\ge\sqrt d$. For each appended row enumerate weights $\log(1+1/n)k$ over positive integers $n$ and integer vectors $\|k\|_2\le n$. These grids are dense in the open ball by coordinate rounding as $n$ grows. Removing the common logarithmic factor on each individual row leaves rational coefficients. Test all required determinants exactly and stop at the first success. A finite intersection of open dense sets contains a grid point, so each step terminates.

## 4. The 28 rows and exact verification

Take $a=6\log(17/16)$. Use the 26 directions of §2 after its six omissions. Append the following two vectors multiplied by $\log(17/16)$.

$$ (1,-2,9,10,3,-6),\qquad (2,-13,-8,3,-2,0). $$

Every integer vector before scaling has squared norm at most 256 and $\log(17/16)<1/16$. For any integer dot product $j$, dividing SiLU by the common scale gives $j/(1+(16/17)^j)$, exactly rational. In [gates.py](gates.py), invert the first 26 rows over the rationals and express the last two as $u,v$ in this basis. All 52 entries of the two rows are nonzero and all 325 determinants $u_i v_j-u_j v_i$ with $i<j$ are nonzero. Together with the base determinant this covers **all 378** two-deletion patterns. The floating-point design search is separate from this exact check.

With exact trusted old measurements and additional good-reading noise of Euclidean norm at most $\eta$, minimize residual norm over all single deletions. If $\rho$ is the smallest singular value over double deletions, coefficient error is at most $2\eta/\rho$. On the common retained readings both the true and the chosen signals have residual at most $\eta$. Apply the singular value bound to their difference. Include old subtraction error in the noise budget if the old readings were estimated.

| Added bank | Minimal singular value after two deletions | Reciprocal | One-outlier float64 trials |
|---|---:|---:|---:|
| 28, two non-sign directions | 0.00005704 | 17,533 | 1,064 |
| 31, common scale, omit mask zero | 0.00457714 | 218.5 | 1,178 |

The 31-row option has about 80 times smaller worst inverse norm **for these two concrete banks**. There is no optimality claim for conditioning across general designs. With one bad scalar of magnitude one, the maximum absolute coefficient errors were below $3\cdot10^{-13}$ and $10^{-13}$ respectively. Two bad readings defeat the tested decoder. These are deterministic mathematical fixtures, not noisy training or a claim about learned systems. Reproduce with [probes.json](probes.json), [gates.py](gates.py), [orbit.py](orbit.py) and the [design sweep](choose_gates.py).
