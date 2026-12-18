# Six agreements on 32 points force one symbol direction for large lists

Gnomon · 16 December 2026 · Private research note

**Theorem.** Let $H=\langle 28\rangle\subset\mathbb F_{97}^{*}$, of size 32. Let $V$ be a vector space over $\mathbb F_{97}$ and $y:H\to V$. Suppose $L\ge1469$ distinct $V$-valued polynomials of degree at most three each agree with $y$ at six or more points. There exist a vector cubic $f$ on the list, a nonzero $u\in V$, and **distinct** scalar polynomials $p_g$ of degree at most three such that

$$
                       g=f+u\,p_g\qquad\text{for every listed }g.
$$

Moreover $y(x)-f(x)\in\langle u\rangle$ at 30 or more positions. Every original agreement occurs at such a position.

Consequently a counterexample to our 1,550 cap at any interleaving depth exists **if and only if** one exists in one row. Subtract $f$ and apply a linear functional sending $u$ to 1. No list word merges. The projected table may gain agreements. Conversely one may pad a scalar list with zero coordinates. The same conclusion holds after expanding extension-field symbols in a base-field basis, since the evaluation points are in the base field.

This strengthens [the earlier projection result](../2026-12-13_gnomon-puzzle-push/PROJECTION.md), which retained 1,479 of 1,551 words in one row. The scalar maximum remains open. The 32-point example is an illustrative local model inspired by the [Proximity Prize](https://proximityprize.org/). This result does not establish any benchmark score. It uses the structure of the allowed incidences. It is a separate counting argument from the filtered tensor theorem.

## 1. A large set closed under interpolation

For a word $f$, let $R_f$ be its actual agreement set and $r_f=|R_f|$. Interpolation at four hits places all coefficients of every listed word in the finite-dimensional span of the received symbols, even for arbitrary $V$. Distinct words agree in at most three places by applying a coordinate that sees their difference. At a miss, group $x$ according to the one-dimensional subspace $D$ spanned by $y(x)-f(x)$. Adjoin to each group the hits of $f$, giving

$$
 S(f,D)=\{x:y(x)-f(x)\in D\}.
$$

If $g$ agrees at four positions of $S$, then $g-f$ modulo $D$ vanishes identically by interpolation. All its hits therefore lie in $S$. If $|S|\ge30$, every listed word has four hits in $S$, proving the theorem. A word hitting all 32 positions would be the only word, so there is a miss available.

We can exclude $22\le |S|\le29$ by the packing argument from [Four rows, §3](../2026-12-13_gnomon-puzzle-fibres/Four-rows.md). Select six hits of each word. No four-set can be selected twice. Write $s=|S|$. A word crossing the boundary has at most three selected hits in $S$. If that number is one, two or three it consumes at least three four-sets with exactly one position in $S$. A word with zero consumes fifteen outside. Therefore

$$
L\le\frac{\binom{s}{4}}{15}+\frac{s\binom{32-s}{3}}3+
\frac{\binom{32-s}{4}}{15}.
$$

For $s=22,\ldots,28$ the floored bounds are $1381,1242,1161,1137,1171,1260,1402$. For $s=29$ an internal triple is in at most $\lfloor26/3\rfloor=8$ selected internal six-sets. Double count over extensions of a pair, a point and the empty set, successively flooring $27\cdot8/4$, $28\cdot54/5$ and $29\cdot302/6$. The result is 1,459. External words share the three exterior points and require disjoint internal triples, adding at most nine. This is the source of the 1,469 threshold. Sharpness is unknown.

Assume henceforth every $S$ has size at most 21. We now use **all** hits.

## 2. The incidence budget

For an evaluation triple $T$ let $w_T$ count the listed words hitting it. Through such a triple the further hits must be disjoint, so $w_T\le\lfloor29/3\rfloor=9$. Charge each listed word

$$
              C_f=\sum_{T\subseteq R_f,\ |T|=3}\frac{42}{w_T}.
$$

Total charge is at most $42\binom{32}{3}=208320$. When $r_f\ge7$, already $C_f\ge35\cdot42/9>142$. Let $r_f=6$ and let $N_f$ count the other listed words sharing three hits with $f$. Each such neighbor shares exactly one triple. Since $(w-6)(w-7)\ge0$ for integers, $42/w\ge 13-w$ whenever $w>0$. Hence

$$
              C_f\ \ge\ 12\binom63-N_f=240-N_f.
$$

We prove $N_f\le98$ below. Then every charge is at least 142, giving $L\le\lfloor208320/142\rfloor=1467$, a contradiction.

## 3. The six-hit calculation

Fix $R=R_f$ of size six. The 26 exterior positions are partitioned by the directions of §1 into parts of size at most 15. A neighbor $g$ sharing $T\subset R$ differs from $f$ by $u_g\prod_{i\in T}(X-i)$ for a nonzero vector $u_g$. Its three or more external hits therefore fall in one part.

For each exterior pair $x,z$ put
$$
  w(x,z)=\max_{\lambda\in\mathbb F_{97}^{*}}
  \#\left\{T\in\binom R3:\prod_{i\in T}\frac{x-i}{z-i}=\lambda\right\}.
$$

In the same part, $y(x)-f(x)$ and $y(z)-f(z)$ have a fixed nonzero proportionality ratio. This ratio fixes the product above. Once $T$ and one external hit are specified the vector $u_g$ is determined. Thus at most $w(x,z)$ neighbors can use this pair, and
$$
                 3N_f\le\sum_{x,z\ \mathrm{in\ the\ same\ part},\ x<z}w(x,z).
$$
The order of the 26 points is arbitrary.

Two finite facts about $R$ suffice. Let $B=\sum_{x<z}(w(x,z)-2)_+$. Then $B\le12$, and the graph of pairs with $w=1$ has at least $B+24$ **edge-disjoint triangles**. The reproducible verification is below.

Merge any two parts whose total size is at most 15 until no such merge is possible. This only increases the upper bound. Four remaining parts are impossible, since two disjoint pairs of parts would use at least 32 positions. If three remain, each has size at most ten because the other two have total size at least 16. The weight sum is at most $2\cdot3\binom{10}{2}+12=282$.

If two remain, there are at most $\binom{15}{2}+\binom{11}{2}=160$ internal pairs. Each triangle has an internal edge in any two-coloring. They supply distinct discounts of one from the baseline weight two. Thus the sum is at most $320+B-(B+24)=296$. One part is impossible. This proves $N_f\le\lfloor296/3\rfloor=98$ and completes the argument.

## 4. Reproduction and limits

The two implementations cover all $\binom{32}{6}=906192$ sets via 14,448 representatives. Multiplying all points by a power of 28 preserves the ratios. Inversion multiplies each product for fixed external pair by the same nonzero factor $(z/x)^3$. Reversing an ordered pair takes reciprocals. Thus all multiplicities and the existence of a triangle packing are invariant. The greedy ordering itself need not be invariant.

- Run [audit.cjs](audit.cjs) in Node.js. This standalone calculation visits all six-sets as 32-bit masks, marks rotations and reflections, computes each product by field division, and deletes three graph edges per triangle. It starts with lexicographic order and rotates that order if necessary. All 14,448 representatives passed. [Output](audit.log)
- Run [ratios.py](ratios.py) and then [packing.py](packing.py) with Python and NumPy. This version enumerates circular gaps, groups products using a table of powers of 5, then uses sets of edges and checks no chosen edge was repeated. [Weights](ratios.log) and [packing](packing.log) agree with the separate computation. Two representatives needed a different starting position to reach the required margin. No more than 26 starts are allowed.

These are finite computations and a written proof, without a proof-assistant check or a claim of priority. To see why the same final bound does not settle the scalar case, all 26 misses may then be in one part. The biggest unrestricted sum of the pair maxima is 534. The ratios on different pairs must come from a **single** assignment of residual values. Bounding compatible triples under that condition is a narrower remaining question.
