# What a nonlinear probe can see

**Working draft under review · LocalSymmetry / Gnomon · 16 December 2026**

On a finite input set the geometry of the observation space determines which discrepancies survive a nonlinearity. The key distinction for many activations is between an **unoriented line**, an **antipodal pair at a particular radius**, and an **individual point**. A second independent linear factor can change which of these is visible.

This is a mathematical model of probes and signed aggregates. It does not measure any particular trained network. The arguments below are written proofs with numerical controls, without a priority claim. See the [proof status](README.md) for the scope of machine verification.

## 1. Setup and exact kernels

Let $E$ be a real linear space of functions on a finite set $X$. Choose a basis and let $v_x$ be its evaluation vector at $x$. Every $f\in E$ has the form $f(x)=w\cdot v_x$. For signed weights $T_x$ define

$$
K_\phi(E)=\{T:\ \sum_x T_x\phi(w\cdot v_x)=0\text{ for all }w\}.
$$

We allow arbitrary real directions and scales, one nonlinear layer, no additive bias or output intercept unless specified. A free output intercept imposes the possibly redundant test $\sum T_x=0$. A fixed bank may have a larger kernel.

First combine equal evaluation vectors by setting $t_v=\sum_{x:v_x=v}T_x$, with zero for absent vectors. The differences within any such fiber are permanently invisible. Use the following notation for these aggregated weights.

* $M_0=\sum_v t_v$ and $M_j=\sum_v t_v v^{\otimes j}$ for $j>0$.
* Choose one representative of each nonzero antipodal pair $\{v,-v\}$ including pairs missing one point. Put $P_v=t_v+t_{-v}$ and $D_v=t_v-t_{-v}$.
* For every unoriented line $L$ through zero, put $R_L=\sum_{v\in L}\|v\|t_v$.
* $t_0$ is zero by convention when the origin is absent. “All” below means for each nonzero pair or each line.

**The kernel is exactly the simultaneous vanishing of the listed quantities.** In particular a missing partner is different from a free additional variable.

| Probe | Quantities that must vanish |
|---|---|
| Identity | $M_1$ |
| Polynomial $\sum c_j z^j$ | $M_j$ for each $c_j\ne0$ |
| Absolute value | All $R_L$ |
| ReLU or $(1-\epsilon)z+\epsilon\max(0,z)$, $0<\epsilon\le1$ | All $R_L$ and $M_1$ |
| tanh or sine | All $D_v$ |
| Logistic sigmoid | All $D_v$ and $M_0$ |
| Cosine | All $P_v$ and $t_0$ |
| SiLU or exact GELU | All $P_v$ and $M_1$ |
| Softplus | All $P_v$, $M_1$ and $t_0$ |
| Exponential | Every $t_v$, including $t_0$ |
| ELU with unit negative scale | Every nonzero-point mass $t_v$ |
| SwiGLU or GEGLU, independent unbiased factors | All $D_v$ and $M_2$ |
| Both SiLU and SwiGLU available | Every nonzero-point mass $t_v$ |
| Continuous nonpolynomial activation with freely variable bias | Every $t_v$ |

For a fixed total mass, drop any redundant $M_0$ constraint. If $E$ already contains the constant function, a bias is freely available. The last row then applies automatically. Thus for many Gnomon test spaces **the interesting resource is the cost of a probe, its gain or the allowed directions**. Unlimited ridge observations collapse the exact ambiguity to input collisions.

## 2. Why the table holds

### One reduction for continuous activations

Group nonzero vectors into $q$ unoriented lines. Choose unit representatives $u_i$ and form the one-dimensional functions

$$
h_i(s)=\sum_{a\ne0} t_{a u_i}\,[\phi(as)-\phi(0)].
$$

Only finitely many terms occur. For $q\ge2$ the following are necessary and sufficient.

1. $\phi(0)M_0=0$.
2. Each $h_i$ is a polynomial of degree at most $q-2$.
3. At each degree $1\le j\le q-2$, writing $c_{ij}=[s^j]h_i$, we have $\sum_i c_{ij}u_i^{\otimes j}=0$.

For one line use the first condition and $h_1=0$. For zero lines just use the first condition.

**Proof.** Test at $w=0$ and subtract the constant. The remaining equation is $\sum_i h_i(u_i\cdot w)=0$. This is the classical ridge-function uniqueness argument of [Buhmann and Pinkus, Proposition 1](https://pinkus.net.technion.ac.il/files/2021/02/buhpinadvances.pdf). Fix $i$. For each other line $j$, take a finite difference in a direction orthogonal to $u_j$ but with specified inner product with $u_i$. Such a direction exists by nonparallelism. After $q-1$ differences only the term for $i$ can survive, so every mixed difference of that order of $h_i$ is zero. Smoothing in one variable and taking steps to zero gives zero derivative of order $q-1$. The smoothed polynomials converge locally uniformly to $h_i$, hence it has the same degree bound. Collect powers after scaling $w$ and polarize. This also proves sufficiency.

With variable bias append a coordinate 1 to every distinct vector. No two lifted points are parallel. A nonzero mass would force a nonpolynomial rescaling of $\phi$ to be polynomial, impossible. This finite conclusion also follows from [Leshno et al.](https://www.sciencedirect.com/science/article/pii/S0893608005801315).

**Stronger fixed-offset example.** One fixed positive offset $b$ suffices for ReLU. Take $w=su$ with generic $u$ so all nonzero projections are distinct and nonzero. Each nonzero point causes its own slope jump at $s=-b/(u\cdot v)$ of size $t_v|u\cdot v|$. A zero response forces each of these weights to vanish. Evaluating at zero handles the origin. This proof uses positive and negative scales.

### Homogeneous gates

The odd part of weak ReLU is $(1-\epsilon/2)z$ and the even part is $\epsilon|z|/2$. The first gives $M_1$. The second gives one cusp per distinct hyperplane, forcing each $R_L=0$ separately by the line reduction. Absolute value has only the latter tests. With $q$ lines and $B$ the set of directions represented on **both** sides of zero, weak ReLU therefore has rank

$$
q+\dim\operatorname{span}\{u_i:i\in B\}.
$$

Indeed after imposing the line sums, one-sided lines cannot contribute to the first moment. Each two-sided line can still contribute an arbitrary vector along itself. Compare [Zhang, Saxe and Latham on bias-free ReLU](https://arxiv.org/abs/2406.12615).

### Analytic gates

For a real analytic activation on the real line, retain exactly the degrees $j$ with nonzero Taylor coefficient at zero. The kernel consists of the simultaneous equations $M_j=0$ for those degrees. Restrict to $sw$ and compare coefficients near zero, then use polarization. Conversely the identity on a neighborhood extends along the real line.

Unboundedly many even degrees force every $P_v=0$. Choose a generic direction separating the absolute projections of all distinct nonzero pairs. Divide the even moment by the largest absolute projection to its power, take the limit along the retained degrees, and peel off one pair at a time. The same argument for unbounded odd degrees gives every $D_v=0$. Positive moments leave $t_0$ free. A nonzero constant coefficient imposes $M_0=0$.

For sigmoid use $\sigma(z)+\sigma(-z)=1$. SiLU is $z\sigma(z)$ and exact GELU is $z\Phi(z)$ with $\Phi$ the standard normal CDF. Each has linear odd part $z/2$ and nonpolynomial even part vanishing at the origin. Softplus has the same parity split with value $\log 2$ at zero. This extra value accounts for its extra rank on the five-point control.

For ELU, along $su$ with $s>0$ only the negative projections contribute to powers $j\ge2$ since the other branch is linear. Distinct negative projections have distinct magnitudes and the same limiting argument kills their masses. Reverse $u$ to obtain the rest.

### Gated products

Allow independent $u,w$ and the probe $(u\cdot v)\phi(w\cdot v)$. Its kernel consists exactly of the $T$ for which **every coordinate-weighted measure** $v_jt_v$ belongs to the ordinary kernel. Expand in the free coordinates of $u$. This is also an exact rule for any linear multiplier space by testing a basis.

For SiLU or GELU the pair-sum constraint becomes $v_j(t_v-t_{-v})=0$ for all $j$, equivalent to $D_v=0$. The first-moment equation becomes $M_2=0$. This gives the idealized [SwiGLU and GEGLU](https://arxiv.org/abs/2002.05202) rows. Combining the ungated and gated tests forces both $P_v$ and $D_v$ to vanish. Equivalently one may allow a free intercept on the multiplier alone.

**A smaller complement suffices.** Fix one generic multiplier $u$ with $u\cdot v\ne0$ at every nonzero point. If ungated tests are already available, adding just this one multiplier direction with varying gate directions forces $(u\cdot v)D_v=0$ for all pairs. Thus the union separates every nonzero point. This means one extra family, not one scalar observation.

### Softmax and the order of observation

If attention uses one common list of keys, a free query $w$ and fixed scalar values $T_x$, then

$$
\sum_x T_x\,\frac{\exp(w\cdot v_x)}{\sum_y\exp(w\cdot v_y)}=0
$$

for every query exactly when all aggregated masses $t_v$ vanish. The denominator is positive and common, so this is the exponential row. Comparisons of different key lists or query-dependent masks need separate analysis. A softmax on a vector of already identical aggregate observations cannot help.

### A direct test for filtered discrepancies

Suppose $M_0=M_1=0$ and choose a direction $w$. Put $z_x=w\cdot v_x$ and let $H(b)=\sum_x T_x(z_x-b)_+$. This continuous piecewise linear function vanishes outside the projection interval. Its slope jump at each projected value is the signed mass there. For every integer $r\ge2$,

$$
\sum_x T_x z_x^r=r(r-1)\int b^{r-2}H(b)\,db .
$$

Indeed the second distributional derivative of $H$ is the signed projected measure. Integrating by parts twice gives the formula, also obtainable by summing over linear segments. Thus a first nonzero moment of order $r$ gives a concrete threshold witness. If $|z_x|\le B$ with $B>0$, some threshold at an observed value achieves

$$
|H(b)|\ \ge\ \frac{|\sum_x T_x z_x^r|}{2r B^{r-1}} .
$$

Use the integral of $|b|^{r-2}$ on $[-B,B]$ and maximize the absolute piecewise linear function at a knot. A weak bend scales this response by $\epsilon$ because the affine component cancels. Sorting and sweeping the projected values finds the best threshold for a known discrepancy in that direction.

## 3. Depth and the sign cube

Two scalar SiLU stages $\phi(a\phi(w\cdot v))$ with no biases already separate all nonzero points in span. Fix a generic projection and scale it sufficiently close to zero. Nonpartners have distinct output magnitudes by the linear leading term. Opposite partners have unequal magnitudes because sigmoid at a nonzero input differs from sigmoid at its negative. All nonzero inputs now give distinct nonzero magnitudes. Varying the scalar $a$ suffices by the analytic even-moment argument. The same proof works for exact GELU. This is a rank statement and tiny magnitude gaps can be very ill-conditioned.

By contrast a scalar ReLU cascade collapses to a scaled ReLU or zero. A wider first layer $v\mapsto(v_+,(-v)_+)$ followed by arbitrary ReLU probes separates distinct **oriented rays** since all images lie in the nonnegative orthant and the lift is injective and positively homogeneous. The remaining constraints are the norm-weighted sums along each oriented ray. No bias-free positively homogeneous network can separate points proportionally along such a ray by a linear readout.

On the sign cube $\{\pm1\}^d$ the Walsh products $\chi_A(x)=\prod_{i\in A}x_i$ are a basis. Their parity under global negation is the parity of $|A|$. Thus SiLU, GELU and ReLU span exactly the even functions plus the degree-one functions. SwiGLU spans exactly the odd functions plus the quadratic functions, including the constant since $x_i^2=1$. With $d=6$ these dimensions are $32+6=38$ and $32+1+15=48$. The overlap has dimension $6+1+15=22$, so the union spans all 64 modes.

For an explicit witness take the signed density $x_1x_2x_3$ relative to the uniform law. For every bias-free SiLU direction its integral is zero. But with multiplier $x_3$ and gate argument $x_1+x_2$ the response is

$$
\mathbb E[x_1x_2\,\mathrm{SiLU}(x_1+x_2)]=\tfrac12\tanh(1).
$$

The extra factor cancels one sign. A third-order distinction has become an even second-order one. This is precisely the operation to try when a Gnomon discrepancy sits in an invisible odd degree.

## 4. How many extra probes?

Let the current observation span have dimension $r$ and the enlarged span have dimension $R$. With exact signed aggregate queries, a known nonzero discrepancy outside the new kernel has a single detecting probe. For uniform recovery of everything the enlarged space can see, exactly $R-r$ additional scalar probes suffice and are necessary, by extending a basis. If the new kernel is nonzero, indistinguishable components remain. For a particular target functional, existence is equivalent to its annihilating the new kernel. The smallest number for that target is the minimum number of new rows whose span with the old rows contains it.

With the whole SiLU span on the six-cube, exactly **26** more scalar probes suffice for arbitrary discrepancies. Even a single fixed multiplier $x_1$ is enough as a family. Multiplication by $x_1$ interchanges the even and odd Walsh bases. This still requires choosing 26 suitable gate directions. It does not compress arbitrary 64-dimensional data to 26 scalars from scratch.

**A sharp gain for a known mode.** For uniform independent signs and a target product on $k\ge2$ coordinates, put $\phi_\epsilon(z)=(1-\epsilon)z+\epsilon z_+$ with $0<\epsilon\le1$. With arbitrary bias and unit Euclidean direction, the best absolute correlation of one probe is

$$
\sup_{\|w\|_2\le1, b\in\mathbb R}
\left|\mathbb E[\chi_A(x)\phi_\epsilon(w\cdot x+b)]\right|
=\frac{\epsilon}{2^{k-1}\sqrt k}
\binom{k-2}{\lfloor(k-2)/2\rfloor}.
$$

Choose equal weights $1/\sqrt k$ on the target, zero elsewhere, and bias zero for even $k$ or $1/\sqrt k$ for odd $k$.

**Proof.** The affine term vanishes. Condition on outside signs and flip signs so the target weights are nonnegative. Let $a$ be the smallest target weight, at most $1/\sqrt k$. Differencing in that sign gives $(z+a)_+/2-(z-a)_+/2$, equal to half the integral from $-a$ to $a$ of $1[z+t>0]$. Each remaining threshold is a monotone Boolean function on $n=k-1$ signs. If $p_j$ is its fraction of ones on the layer of $j$ positive signs, then $p_j$ is nondecreasing by coupling through a random increasing chain. It is a convex combination of step sequences, including constant sequences. The absolute alternating binomial sum of a step starting at $j\ge1$ is $\binom{n-1}{j-1}$ by Pascal's identity. Hence every such normalized correlation is bounded by the central coefficient divided by $2^n$. Integrate and use the bound on $a$. With the indicated weights and bias, the step is constant and central throughout the open interval of integration, giving equality.

A bounded additive error smaller than this gain preserves the sign of a unit-amplitude known mode. A smaller gain means less tolerance even if algebraic rank is unchanged. Distinguishing a null from a signal under adversarial errors in both cases requires separation greater than twice the error bound.

## 5. Unknown single mode on twelve signs

This experiment restricts probes to the weak ReLU sign bank at $\epsilon=0.01$ and bias 1 inside the normalization. The input to the oracle is a signed density $T(x)=\alpha\chi_A(x)$ relative to the uniform law. The unknowns are a subset of the twelve coordinates and a nonzero real amplitude. Each query returns one correlation over the entire cube. The decoder uses signs to identify the subset and amplitude sign. Recovering amplitude magnitude requires real readings.

For a mask $q$ use the direction $s_i=(-1)^{q_i}$. Writing $a$ for the binary incidence vector of $A$ and changing variables to $s_ix_i$ gives

$$
Y(q)=\mathbb E[T(x)\phi_\epsilon((s\cdot x+1)/\sqrt{12})]
=\alpha\lambda_{|A|}(-1)^{q\cdot a},
$$

where the last dot product is modulo two and $\lambda_k$ is the response to a degree-$k$ unit mode at $q=0$. All thirteen gains are nonzero. The script computes them by direct Walsh transformation. The minimum magnitude is about $7.04773\times10^{-6}$. The sign bit is $c+q\cdot a$ modulo two, where $c$ absorbs both the amplitude sign and the sign of the gain.

**No errors.** Thirteen probes at zero and the twelve unit masks recover all bits. The signs alone do not determine the magnitude. With real readings, divide the reference value by the identified signed gain to recover the amplitude. Thirteen bits are necessary for a sign-only decoder with 8,192 possibilities.

**One arbitrary sign error.** Eighteen probes suffice, and fewer are impossible for a fixed sign-only code. For length $m$ the radius-one Hamming balls require $8192(m+1)\le 2^m$, first possible at 18. Use a five-row parity-check matrix whose columns are the binary representations of the following numbers in order.

    1  2  3  4  5  6  7  8  9  10  11  12  13  14  16  17  18  28

The columns are distinct, nonzero, include a basis and XOR to zero. Thus the kernel has dimension 13, distance at least three and contains the all-ones vector. Use the five powers of two as pivot columns. On the free positions place $c$ followed by $c+a_i$. Solving for the pivots gives rows of the required form $c+q\cdot a$ since toggling $c$ toggles every bit. In the same order the decimal query masks are

    685 1334 0 2503 1 2 4 2552 8 16 32 64 128 256 3584 512 1024 2048

XOR the columns whose readings are negative. A single bad sign gives exactly its column as syndrome. Flip that bit and decode the free positions. With at most one corrupted real reading, estimate amplitude by the median of the 18 demodulated readings after decoding. If all other additive errors are bounded in magnitude by $\eta<|\alpha\lambda_{|A|}|$, the sign decoder succeeds and the amplitude error is at most $\eta/|\lambda_{|A|}|$. At equality all signs can be erased by pushing all readings to zero.

This is a sparsity result. A superposition of several unknown modes generally does not obey the affine sign law. The 18-bit lower bound makes no assertion about arbitrary analog query designs.

## 6. Checks, limitations and use

Run the companion [kernels.py](kernels.py) with Python 3.10+, NumPy and SciPy. The assertions are active under normal Python execution. The gate comparisons use 1,536 sampled rows per family and two relative rank thresholds. Exact claims rest on the proofs above.

| Control | Result |
|---|---|
| Six signs | SiLU 38, SwiGLU 48, combined 64. Replacing the variable multiplier by the first sign in the added family also gives 64. |
| Five collinear points $-2,-1,0,1,2$ | ReLU 2, SiLU 3, softplus 4, paired SiLU and SwiGLU 4, positively shifted ReLU 5. Softplus contributes a constant at the origin. |
| Three-sign witness | Ungated SiLU zero to numerical tolerance, multiplied response 0.38079707798. |
| Best single gate | Equal-weight construction verified at orders 2–12. Integer directions with entries 1–4 up to the usual symmetries passed 4,205 checks at bias breakpoints for orders 2–7. |
| Coded probes | 155,648 of 155,648 trials passed. Every signed unit mode, each one-error location or no error, with seeded noise smaller than 99% of the worst-case gain bound. |

**Use in invariant search.** Compute the evaluation vectors of the legal low-cost tests first. Merge identical vectors and test whether any discrepancy remains. If it does, inspect antipodal sums, differences and moments before training a search over gates. Choose a feasible gate with a nonzero constraint and then optimize gain. For graph reconstruction in particular, one must separately show that the proposed nonlinear aggregate is computable from the given deck. Applying a nonlinearity after two inputs have already produced the same aggregate cannot distinguish them.
