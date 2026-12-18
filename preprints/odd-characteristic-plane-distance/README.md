# Odd-characteristic point–flat dual code distance, the two-sign theorem, and cylinder lift `R2.H1`

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

[Two-sign plane theorem](TwoSigns.md) · [All-dimensions point–flat distance](AllFlats.md) · [Cylinder upper bound `R2.H1` (Lean 4)](arxiv-2601.12451.R2.H1.lean) · [Finite check script](check.py) · [Sibling `R2` reduction](../f97-cubics-and-koalabear-lemmas/lean/arxiv-2601.12451.R2.lean) · [Citation](CITATION.cff)

Let $q = p^e$ for an odd prime $p$ and $e \ge 1$, and set $h = (q - p)/(p - 1)$ and $d_0 = 2q - h$. On the Desarguesian projective plane $\mathrm{PG}(2, q)$, the classical upper bound $d(\mathcal{C}_1(2, q)^\perp) \le 2q - h$ arises from the graph $(x, x^p)$ minus the undetermined points at infinity (Lavrauw–Storme–Van de Voorde 2008/2010).

In [TwoSigns.md](TwoSigns.md) (**Part A, §§1–3**, independently audited by a hostile referee), we give an elementary algebraic lower-bound proof via the gradient syzygy $\nabla P = Q(X \times X^{[q]})$, the invariant ring $U = \mathbb{F}_q[Y, Z]/(Y \cdot Z)$, and the binary crossing form $f_i(u, v) = \mathcal{L}_{(0,u,v)}(0, v, -u)$ establishing unconditionally for **every** odd prime power $q = p^e$:
$$
d\bigl(\mathcal{C}_1(2, q)^\perp\bigr) = 2q - \frac{q - p}{p - 1},
$$
together with the two-symbol and bisecant theorem at equality. **Part B (§§4–5)** derives the global $p$-power equality vector and deduces that the smaller sign class is collinear whenever $e$ is prime or $e = 4$. [AllFlats.md](AllFlats.md) extends the exact minimum weight to
$$
d\bigl(\mathcal{C}_t(n, q)^\perp\bigr) = q^{n-t-1}\left(2q - \frac{q - p}{p - 1}\right)
$$
in both $\mathrm{PG}(n, q)$ and $\mathrm{AG}(n, q)$ for all $1 \le t < n$.

Alongside the written proofs, [arxiv-2601.12451.R2.H1.lean](arxiv-2601.12451.R2.H1.lean) completes and machine-checks **`OMA.solution : H1`** in Lean `v4.33.0` + Mathlib (`EXIT=0`, zero `sorryAx`, `[propext, Classical.choice, Quot.sound]`), discharging the weight upper-bound branch `H1` of the formal reduction `R2` ([arxiv-2601.12451.R2.lean](../f97-cubics-and-koalabear-lemmas/lean/arxiv-2601.12451.R2.lean)) for Adriaensen's Cylinder Conjecture (`arXiv:2601.12451`, Conjecture 1.10).

## Contents and verification status

| Component | File | Status | What is proved |
|---|---|---|---|
| Planar minimum weight & two-symbol theorem | [TwoSigns.md](TwoSigns.md) (Part A, §§1–3) | **Independently refereed written proof** | Unconditional lower bound $(p-1)d \ge (2p-3)q + p \iff d \ge 2q - h$ for all odd $q = p^e$; at equality exactly two opposite nonzero symbols occur and every mixed line is a bisecant. |
| Global $p$-power equality vector & collinearity | [TwoSigns.md](TwoSigns.md) (Part B, §§4–5) | **Independently refereed written proof** | Homogeneous $p$-power vector $L$ of degree $\delta \le h/2$ with $Q = c \det(X, X^{[q]}, L)^{p-2}$; collinearity of the smaller class for prime $e$ or $e = 4$. |
| All-dimensions point–$t$-flat distance | [AllFlats.md](AllFlats.md) | **Independently refereed written proof** | Exact minimum weight $q^{n-t-1}(2q - h)$ in $\mathrm{PG}(n, q)$ and $\mathrm{AG}(n, q)$ for all $1 \le t < n$, plus conditional hyperplane equality classification. |
| Cylinder upper bound `H1` in Lean 4 | [arxiv-2601.12451.R2.H1.lean](arxiv-2601.12451.R2.H1.lean) · [R2_H1.log](R2_H1.log) | **Lean 4.33.0 + Mathlib** (`EXIT=0`, Std 3 axioms) | Complete machine-checked proof of `UpperCylinder.lift_word` and `OMA.solution : H1` (zero `sorryAx`). |
| Finite parameter & graph verification | [check.py](check.py) · [check.log](check.log) | **Exact Python standard-library check** (`EXIT=0`) | Verifies the graph construction over $\mathbb{F}_p, \mathbb{F}_{p^2}$ ($p \in \{3,5,7,11\}$), $\mathbb{F}_{27}$, $\mathbb{F}_{125}$, and all parameter inequalities across $120$ odd prime powers. |

## Reproduce

Run the finite checks (Python 3.10+ standard library only):

~~~sh
python check.py
~~~

`arxiv-2601.12451.R2.H1.lean` checks against Lean `v4.33.0` + Mathlib together with `OMAReductions.R_arxiv_2601_12451_R2` and `OMAStatements.S_arxiv_2601_12451`. See [R2_H1.log](R2_H1.log) and [check.log](check.log).

## Scope and prior work

- **Prior work explicitly credited:** The upper bound $2q - h$ and projective reduction are classical (Lavrauw–Storme–Van de Voorde 2008, 2010); see also De Boeck–Van de Voorde (`arXiv:2203.16129`), Csajbók–Longobardi–Marino–Trombetti (*Combinatorica* 2026), and Adriaensen (`arXiv:2601.12451`). We make no priority claim relative to concurrent unpublished manuscripts.
- **What is in Lean vs. on paper vs. open:** `OMA.solution : H1` (lifting a plane word to a cylinder) is machine-verified in Lean 4.33.0. The proofs in `TwoSigns.md` and `AllFlats.md` are refereed paper proofs not yet formalized in Lean 4. Full classification of equality words for general composite $e \notin \{4\} \cup \text{primes}$, higher-codimension cylinder classification, and the second reduction subgoal `H2` of `R2` remain open.
