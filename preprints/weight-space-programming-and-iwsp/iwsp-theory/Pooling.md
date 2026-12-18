# Choosing the least additional information for a late prompt

The existing project asks what a common prompt can recover. Here the designer can change a fixed sensor before pooling. These two interfaces give different answers.

## A single object

For each current observation count the distinct requested answer profiles among the compatible states. If the maximum is $m$, the unrestricted number of additional Boolean outputs is $\lceil\log_2m\rceil$. Identical output tags cannot stand for two distinct profiles in the same fiber. Conversely assign distinct tags *within* each fiber and reuse them elsewhere. When only certain gates are legal, every pair in a fiber needing different answers must be separated by a chosen gate. This is a finite set cover, solved exactly for small palettes in [plan_bits.py](plan_bits.py).

For nine labeled objects colored with at most three colors the equality matrix gives row counts $d_i$ including each item itself. The pair total $P=(\sum_i d_i-9)/2$ has precisely two ambiguous fibers on the 12 shapes.

| Pairs | Occupancies | Matching triples | Singleton present |
|---:|---|---:|---|
| 12 | 4,4,1 | 8 | Yes |
| 12 | 5,2,2 | 10 | No |
| 16 | 6,2,1 | 20 | Yes |
| 16 | 5,4,0 | 14 | No |

One bit suffices and is necessary. Form $b=1-[1-\sum_i[2-d_i]_+]_+$. Encode $2P+b$ using ten interior hinges on the twelve possible integer keys. Differences of two adjacent hinges divided by their knot spacing give cumulative steps at these keys. The extreme hinges are affine or zero. Differences of the steps give the twelve one-hot selectors. A fixed triple count is a linear combination of them. For shared signed prompt values $p_j\in[-1,1]$ and selector bits $I_j$, sum $[I_j-1+p_j]_+-[I_j-1-p_j]_+$.

The 20 scalar ReLUs for fixed triples are nine row gates, one clamp and ten shared interior gates. Signed selection uses 24 more. The explicit direct row reference computes $\sum_i\sum_{j=2}^8[d_i-j]_+/3$ with 63 scalar ReLUs. The identity follows by summing consecutive integers. Both start with the equality matrix, both permit affine skips. The reference handles unrestricted colors. These are implementation counts, with no minimal-width or latency conclusion. [Exhaustive replay](colors.log) verifies both circuits on all 19,683 labeled inputs. The optimal predictor using only P gets 17,037 right. The new bit reduces sensor cost, leaving the 12-coordinate arbitrary shape prompt unchanged.

The initial size-2-only conjecture at twelve objects failed. A shared detector for size 1 **or** 6 separated every pair across all 101 profiles at sizes 1–12 with at most three colors, when n is known. It uses row function $[2-d]_++[d-5]_+-2[d-6]_++[d-7]_+$ then the same clamp. The [frozen extrapolation](scope.log) fails at 13 on $(8,5,0)$ versus $(9,2,2)$, both with 38 pairs. At 24 the shapes $(13,11,0),(15,8,1),(16,5,3)$ all have 133 pairs, ruling out **any** one-bit repair for all shape questions. Failure of this particular bit need not imply impossibility for others.

## An arbitrary probability distribution

The previous two scalars do not work on mixtures. Equal mixtures of 432 and 441, versus 333 and 531, both give mean pair count 11 and singleton frequency 1/2. Mean triples differ, 6.5 versus 7.

Let $F$ be the span of measured functions, including the constant, and $G$ the span of desired prompts on a finite support. The least number of extra prompt-independent scalar expectations, with arbitrary functions available, is
$$r=\dim(F+G)-\dim F.$$
Add a basis modulo $F$. Conversely, if the enlarged span misses a task, a signed vector orthogonal to every reading detects that task. It has total mass zero. Small positive and negative perturbations of the uniform law therefore fool even a nonlinear decoder. With restricted sensors this is a lower bound. The full score histogram attains it using ordinary hinges at score knots, since those hinges together with mass span the full score table. For a proper subspace a single expectation of a composed function need not be one neuron.

### Computing r and the old measurement coefficients

Take the Cartesian product of finite word blocks, integer scores added to a fixed offset, and a support promise that total score is at least q. Distributions inside the support are unrestricted. Existing measurements are every digit marginal through order d. This uses the earlier [filtered layout calculation](../2026-12-16_gnomon-puzzle-transfer/Layouts.md). It does not treat a general support relation or a two-sided score constraint.

1. Order each local state's column by decreasing score. Eliminate indicator products by increasing degree, keeping each accepted row's first nonzero column as pivot. Products of newly accepted raw tests by single-digit predicates suffice for the next layer, since multiplying a lower layer by a predicate raises degree by at most one. Reorder accepted rows by pivot. The resulting matrix is upper triangular, retaining each row's filtration degree.
2. A primal row can be supported only at scores at most its pivot score. The dual measure is a column of the inverse and lives at scores at least its pivot score. Tensor these pairs. Primal products with pivot score below q restrict to zero. All legal duals keep their full support, so surviving primal and dual products are still biorthogonal, up to the stored nonzero scales. They form a basis on the tail, since the pivots index the legal states bijectively. The old span is precisely the surviving primal products through degree d.
3. Push the remaining higher-degree duals onto score bins. Their row rank is r for all score questions. Pair these rows with a smaller task table to compute the corresponding restricted rank. To avoid global enumeration multiply signed local histograms by convolution. After each block retain a basis in each **total degree and pivot score** group. This is exact by bilinearity, since membership under later cuts depends only on the group and continuation. The basis size depends on the reachable scores and grades. An exponential range of distinct sums can still be expensive.
4. Select independent hinge columns on this residual matrix. Solve for their coefficients in a target prompt and subtract. All high duals now vanish. The remaining low coefficients are obtained by pairing with the legal low duals and dividing by their scales. [compiler.py](compiler.py) expands the low primal rows into raw digit predicates. This last step can cost exponentially more than the dimension test.

### Application

On the archived conditional models A and B with support restricted to score at least 137, reachable scores are 137, 138, 139, 140. Full law recovery takes orders 8 and 7. The minimum extra channels for all score prompts are identical in both.

| Marginal order | 0 | 1 | 2 | 3 | 4 | 5 or more |
|---|---:|---:|---:|---:|---:|---:|
| Missing dimensions | 3 | 3 | 2 | 2 | 1 | 0 |

At order two the existing measurements give the mean. Two hinges at 138 and 139 suffice. For lower bounds let $e_i$ denote local point masses in original zero-based order, $Q=e_0-e_1-e_2+e_3$ and $P=e_2-e_{24}$. Each of the products
$$ Q\otimes e_0\otimes P\otimes e_1\otimes e_j,\quad j=0,3,$$
has eight legal entries, cancels on every two-digit observation, and pushes to $B_1=(1,-2,1,0)$ or $B_2=(0,1,-2,1)$. Indeed Q kills every one-digit event in the first block, P kills constants, and no two observed digits can reach both required degrees. Divide each sign class by four for probability-law examples. For order three use $Q\otimes e_0\otimes e_j\otimes e_1\otimes Q$ with $j=24,2$. At order four replace $e_j$ by P, obtaining $B_2-B_1$. [certificate.py](certificate.py) checks these claims and every formula in [recipes.json](recipes.json) on all 1,068 and 524 legal layouts. At order five the expansions need only 29 and 28 distinct indicator tests including mass. This is a sufficient family, with no minimality claim on raw tests.

## Exact noise guarantee for two extra measurements

Assume all existing order-two marginals are exact, the two additional scalar expectations are of **score-only** functions bounded by one, and each has independent adversarial error at most $\delta$. Allow any common score prompt in $[-1,1]^4$ and any decoder. For $0<\delta\le1/5$ the optimal worst absolute error over all laws and prompts is **$5\delta/4$** on both models.

Put $x=S-137$, $h_1=[x-1]_+$ and $h_2=[x-2]_+$. Centered range-normalized hinges $h_1-1,2h_2-1$ have inverse gain 6. Use instead
$$u=1-2x+2h_1+2h_2,\qquad v=1-2x+4h_1-4h_2.$$
Their score tables are $(1,-1,-1,1)$ and $(1,-1,1,-1)$. The same two hinges and affine skip suffice. With the mean fixed every score discrepancy is $z=\alpha B_1+\beta B_2$. Then $X=u\cdot z=2(\alpha+\beta)$ and $Y=v\cdot z=4(\alpha-\beta)$. Directly,
$$N=\|z\|_1=\max\{|X|,|Y|,|X|/2+3|Y|/4\}.$$
This gives the upper bound by inversion. The old normalized hinges instead measure $\alpha,2\beta$, giving gain 6 at $(\alpha,\beta)=(1,-1/2)$. An exact [finite check](stability.log) also compares all 120 pairs of sign rows.

For any two bounded score rows their restrictions are linear forms on $(X,Y)$ dominated by N. We show there is a direction of norm $5/4$ where both readings are at most one in magnitude. Otherwise testing both axes gives coefficients greater than $4/5$ in magnitude on each respective axis. They belong to different rows because $N(1,2/3)=N(1/2,1)=1$ and signs can be flipped independently. Reorder and orient the rows as $(a,b),(c,d)$ with $a,d>4/5$. The same two tests give $|b|\le1.5(1-a)$ and $|c|\le2(1-d)$, so the determinant is positive. Invert at $(1,1)$ and $(1,-1)$. By averaging the two lower bounds from $|X|/2+3|Y|/4$, the larger norm is at least
$$\frac{d/2+3a/4}{ad-bc}\ \ge\ 5/4.$$
Indeed with $A=1-a,B=1-d$ the numerator minus $5/4$ times the determinant is at least $A/2+3B/4-5AB\ge0$ since $0\le A,B<1/5$. Scaling down gives a contradiction.

Lift that direction via the two eight-entry witnesses to L on layouts. Its norm is at most $8(|\alpha|+|\beta|)=8\max(|X|/2,|Y|/4)\le5$. Choose a probability law dominating $\delta|L|$ and perturb by $\pm\delta L$. The two laws give identical old observations and can be made to give identical noisy new readings. The prompt $\operatorname{sign} z$ forces the claimed error by half the separation. This proof strengthens the initial sign-pair search to arbitrary bounded score rows and includes nonlinear decoders.

### Measurement boundaries

The [frozen circuit](network.py) receives ten selected digit indicators and uses two additional binding gates to compute $S-137$ on the promised support. The old mean uses available pair measurements. Extra outputs must be collected before pooling. The ten bits cannot verify the promise. The separate guard checks the full raw layout and rejects all below-floor examples. Unrestricted histogram orders remain 10 and 8. No extrapolation to the unknown origin of a puzzle is intended.

[Replay](replay.log) tests all 128,952 admissible layout and ternary-prompt pairs, dyadic mixtures and a 1/256 signed prompt grid. The random mixture control uses a float64 mean cast to float32, with float32 sensors and decoder. Maximum observed error on the grid was below $1.4\cdot10^{-7}$. Rounding arbitrary bounded prompt entries to this grid separately costs at most $1/512$ on probability laws in real arithmetic. A general continuously varying prompt and continuously varying histogram require a bilinear readout or approximation.
