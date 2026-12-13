# How many observations does a prompt need?

**LocalSymmetry / Gnomon · 13 December 2026 · AI-assisted research note**

Take 90 objects, each carrying a color. Consider these two lists of color frequencies.

| Population | Sizes of its color classes |
| --- | --- |
| A | 17, 17, 16, 11, 10, 10, 3, 3, 3 |
| B | 18, 15, 15, 15, 8, 8, 7, 2, 1, 1 |

Draw six distinct objects uniformly, record which draws share a color, and discard their identities and the color names. **Every equality pattern has exactly the same probability in A and B.** Yet the populations have nine and ten colors respectively. Even an oracle giving the entire distribution cannot answer the prompt “Are there ten colors?” for both.

This is a sharp transition for this observation model. At 89 objects, the exact distribution determines the sorted list of frequencies. The lower bound uses an exhaustive finite computation. The sampling equivalence and the obstruction at 90 have short proofs below. These results concern exact observations, with no claim of novelty, independent peer review or formal certification.

## 1. Observation model and equivalence

Write $\lambda=(a_1,\ldots,a_m)$ for a partition of a known mass $n$ into positive parts. Allow any number of parts. For $1\le k\le n$, the input consists of the law of the equality relation on $k$ ordered draws without replacement. One may marginalize to smaller orders. Identity links between samples, the occupied class count and named labels are **not supplied**.

**Lemma.** Two populations of the same mass have equal laws exactly when all their power sums $p_r=\sum_i a_i^r$ agree for $1\le r\le k$.

**Proof.** The probability that the first $r$ draws all agree is $b_r/\binom nr$, where $b_r=\sum_i\binom{a_i}r$. Passing between $b_1,\ldots,b_k$ and the power sums is an invertible triangular change of basis over the rationals. Its diagonal entries in the power-to-binomial direction are $1/r!$.

Conversely, fix a particular partition of the draw positions into blocks of sizes $d_1,\ldots,d_s$. Write $(x)_d=x(x-1)\cdots(x-d+1)$. The number of ordered samples realizing that relation is

$$
\sum_{i_1,\ldots,i_s\ \mathrm{distinct}}\prod_{j=1}^s (a_{i_j})_{d_j}.
$$

Enforce distinct indices by inclusion-exclusion over equalities $i_u=i_v$. Each term factors over connected components $C$ of the chosen equalities. A factor is $\sum_i\prod_{j\in C}(a_i)_{d_j}$, a linear combination of $p_1,\ldots,p_k$ because the polynomial has zero constant term and degree at most $k$. Divide the count by $(n)_k$. ∎

The example has common powers $(90,1182,17334,267462,4250070,68826102)$. The seventh powers differ. With a common prompt for both inputs, any deterministic decoder of these first six moments returns the same value on both. For the indicator of ten classes, worst-case absolute error is at least $1/2$. Increasing the prompt dimension cannot fix this missing information. Supplying the occupied class count would defeat this particular witness.

The [indexed triple experiment](../README.md) keeps track of *which* objects appeared together. It can distinguish these populations even with some marks missing. The anonymous experiment here discards that incidence information.

## 2. First failures of separation

Let $M_k$ be the least mass admitting two distinct partitions with equal positive powers through $k$. A tie at one mass persists at every larger mass by adjoining the same number of ones to both sides. Thus checking separation at a single mass $n$ rules out every smaller mass. For $k=1$ the first failure is $2$.

| Order $k$ | Last mass checked with separation | Distinct vectors checked | Witness mass | Conclusion |
| ---: | ---: | ---: | ---: | --- |
| 2 | 5 | 7 | 6 | $M_2=6$ |
| 3 | 13 | 101 | 14 | $M_3=14$ |
| 4 | 27 | 3,010 | 28 | $M_4=28$ |
| 5 | 47 | 124,754 | 48 | $M_5=48$ |
| 6 | 89 | 49,995,925 | 90 | $M_6=90$ |
| 7 | 102 | 241,265,379 | 150 | $103\le M_7\le150$ |

**Witness construction.** For a list of $k+1$ positive shifts form $F(z)=\prod_t(1-z^t)=\sum_i c_i z^i$. For each $i>0$ place $i$ in A with multiplicity $\max(c_i,0)$ and in B with multiplicity $\max(-c_i,0)$. Since $F$ vanishes to order $k+1$ at one, applying $(z\,d/dz)^r$ and evaluating at one gives equal powers for $1\le r\le k$, with a difference at $k+1$. The constant coefficient is irrelevant for positive powers. The six lists of shifts, in order from $k=2$ through $7$, are

| Order | Shifts |
| ---: | --- |
| 2 | 1, 1, 2 |
| 3 | 1, 1, 2, 3 |
| 4 | 1, 1, 1, 2, 3 |
| 5 | 1, 1, 2, 3, 4, 5 |
| 6 | 1, 1, 2, 2, 3, 4, 5 |
| 7 | 1, 1, 2, 2, 3, 4, 5, 7 |

This is a weighted variant of the [Prouhet–Tarry–Escott problem](https://www.cecm.sfu.ca/~pborwein/PAPERS/P98.pdf), using the classical polynomial formulation. Padding with zeroes makes lengths equal without changing any positive powers. Here we minimize **total mass per side** and permit different numbers of positive parts.

## 3. Bounds that do not require a computer

For every tie, cancel common parts and add a constant coefficient to its signed difference polynomial to make $F(1)=0$. Equal powers force a root of multiplicity at least $k+1$. Descartes’ rule of signs requires at least $k+2$ nonzero coefficients, of which at least $k+1$ have positive exponents. The sum of the masses of the two sides is at least $1+\cdots+(k+1)$. Conversely, taking every shift equal to one gives the binomial construction. Thus

$$
\left\lceil \frac{(k+1)(k+2)}4 \right\rceil\le M_k\le(k+1)2^{k-1}.
$$

A counting argument also gives $M_k=O(k^4\log^2(k+1))$. There are at most $(n+1)^{k(k+1)/2}$ vectors of positive powers, since $p_r\le n^r$. Every subset of $\{2,\ldots,m\}$ gives a distinct partition by filling with ones, provided $m(m+1)/2\le n$. With $m=\lfloor\sqrt n\rfloor$ this gives at least $2^{m-1}$ partitions. For $n=\lceil C k^4\log^2(k+1)\rceil$ and sufficiently large absolute $C$, the latter count exceeds the former by comparing logarithms. No optimal growth rate is claimed.

## 4. Reproduction and limits

Run with Python 3 and a C++17 compiler supporting unsigned 128-bit integers. The last command is optional and requires about 1.8 GiB for its vector alone.

```sh
python3 witnesses.py
g++ -O3 -std=c++17 -Wall -Wextra check.cpp -o check
./check
./check --seven
```

- [witnesses.py](witnesses.py) expands the products and verifies powers using arbitrary-precision integers. Separately it counts all subset shapes by adding one class at a time, checking totals against the binomial coefficients. Exchangeability makes ordered equality patterns of a given shape equiprobable.
- [check.cpp](check.cpp) enumerates nondecreasing lists of non-unit parts of total at most $n$, completing each uniquely with ones. It checks the count against a separate partition recurrence. For orders two through six it packs the $b_r$ with $r\ge2$ into an exact mixed-radix integer. Each digit is bounded by $\binom nr$, so the bases are one larger, with a width check. Sorting proves all these keys distinct.
- For order seven the program instead computes a fixed linear combination of the binomial counts modulo $2^{64}$. Equal vectors necessarily give equal keys. Every key was distinct, which certifies separation with no probabilistic inference. A repeated key would stop this check as inconclusive.
- [Expected output](results.txt) records the witnesses and counts. The finite checks do not establish a general formula for $M_k$. The main open tests are to narrow the order-seven interval and to repeat the analysis with the number of occupied classes supplied.

No conclusion about finite-sample estimation, recovering a named pair of objects, or computational hardness for another system follows from these thresholds.
