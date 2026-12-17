# Discriminating tests for complementary observations

**Working note · 16 December 2026.** Start with the full span of unbiased SiLU or exact GELU probes on a finite set of distinct nonzero vectors. Every extra multiplier $g$ gives a family of tests $g(v)\phi(w\cdot v)$ with free $w$. The results below count dimensions of spans. They do not assume that a single evaluation supplies an entire family.

## Which pairs survive?

The base kernel has zero mass on unpaired vectors. On paired vectors choose one representative $v$ per antipodal pair and write the two masses as $a_v,-a_v$. The remaining base constraint is $\sum_v a_v v=0$.

For multipliers $g_1,\ldots,g_m$, let $U$ consist of representatives for which $g_j(v)=g_j(-v)$ for **every** $j$. The exact residual nullity is

$$
|U|-\operatorname{rank}\left[\begin{pmatrix}v\\g_1(v)v\\\vdots\\g_m(v)v\end{pmatrix}\right]_{v\in U},
$$

with one column per surviving pair. Indeed the pair-sum constraints on the weighted masses eliminate $a_v$ outside $U$. On $U$ the first-moment constraints are precisely the displayed matrix times $a$, up to a factor of two. Thus a null vector gives a concrete surviving discrepancy. If the origin is present its mass remains free. Combine identical evaluation vectors first.

For **odd** multipliers this reduces to $|U|-\dim\operatorname{span}U$, where $U$ is the common zero set among paired representatives. A generic real linear combination of the multipliers has exactly that same zero set, since only finitely many proper hyperplanes of bad coefficients must be avoided. This conclusion need not hold for even multipliers.

## Six-sign tests

Use uniform signs $x_1,\ldots,x_6$. An exact base matrix has the 32 even Walsh monomials and the six individual signs as rows. Append copies multiplied entrywise by the indicated functions.

| Added multiplier families | Rank | Invisible dimensions |
|---|---:|---:|
| None | 38 | 26 |
| $x_1+x_2$ | 53 | 11 |
| $x_1+x_2+\delta x_3$ for $0<\delta<2$ | 64 | 0 |
| $x_1x_2$ alone | 42 | 22 |
| $x_1x_2+x_3x_4$ as one multiplier | 44 | 20 |
| $x_1x_2$ and $x_3x_4$ separately | 46 | 18 |

**Rank versus gain.** The first odd multiplier ties 16 pairs spanning the hyperplane $x_1=-x_2$. The perturbation breaks all ties. Yet the signed density $T=(1-x_1x_2)x_3x_4x_5$ is invisible to the base, vanishes after multiplication by $x_1+x_2$, and gives

$$
\mathbb E[T(x)(x_1+x_2+\delta x_3)\operatorname{SiLU}(x_4+x_5)]
=\delta\tanh(1)/2 .
$$

For any bounded gate output of absolute value at most one, this perturbed family has response at most $\delta$ on $T$, since $\mathbb E|T|=1$. Report the gain and normalization alongside the rank.

**One family versus two.** An even multiplier applied to an even row stays in the base span. Only the six linear rows can add dimensions. The two separate even multipliers each generate four new cubic monomials, all eight distinct. No single combination can attain that gain in rank. Their sum adds six dimensions, four individual cubics and two independent sums of cubics with disjoint supports.

## Two failure controls

* **Information lost before gating.** For the uniform density $T=x_1x_2x_3$ on signs, the correlation with each linear probe is zero. Applying any scalar function to those zero correlations cannot distinguish $T$ from zero. Weighting the inputs by $x_3$ before averaging against $\operatorname{SiLU}(x_1+x_2)$ gives $\tanh(1)/2$. In reconstruction problems, prove that the data retain the joint values needed to perform this multiplication.
* **A hidden second mode.** In the sign-mask experiment take distinct Walsh modes of the same order, with nonzero common gain. Compare $\chi_A$ with $\chi_A+\tfrac12\chi_B$. Every sign reading agrees even if all masks are queried, since the second contribution has half the magnitude of the first. A sign-only decoder cannot rule out that mixture. Retain amplitudes or vary the probe family.
