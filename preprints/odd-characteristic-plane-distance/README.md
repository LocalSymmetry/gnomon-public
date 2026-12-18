# Odd-characteristic point–flat dual code distance, the two-sign theorem, and cylinder lift `R2.H1`

**Working draft under review · LocalSymmetry / Gnomon · 18 December 2026**

[Two-sign plane theorem](TwoSigns.md) · [All-dimensions point–flat distance](AllFlats.md) · [End-to-end Lean 4 Part A stack: Core](TwoSignsCore.lean) · [Geometry](TwoSignsGeometry.lean) · [Syzygy](TwoSignsSyzygy.lean) · [Distance](TwoSignsDistance.lean) · [Part A Lean log](TwoSignsPartA_lean.log) · [Cylinder upper bound `R2.H1` (Lean 4)](arxiv-2601.12451.R2.H1.lean) · [Finite check script](check.py) · [Sibling `R2` reduction](../f97-cubics-and-koalabear-lemmas/lean/arxiv-2601.12451.R2.lean) · [Citation](CITATION.cff)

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

Alongside the written proofs, **all of Part A** and the cylinder lift **`R2.H1`** are machine-verified end-to-end in Lean `v4.33.0` + Mathlib (`EXIT=0`, zero warnings, zero `sorryAx`, strictly `[propext, Classical.choice, Quot.sound]`):
- **4-file end-to-end Lean `v4.33.0` formalization of `TwoSigns` Part A (`6,675` lines total, [TwoSignsPartA_lean.log](TwoSignsPartA_lean.log)):**
  - [TwoSignsCore.lean](TwoSignsCore.lean) (`953` lines): 11 core arithmetic, finite-grid injectivity, localization-free `phiCross` kernel / $Y_0$-saturation / denominator removal, and mod-$p$ residue-separation ($f_i \ne 0$) theorems.
  - [TwoSignsGeometry.lean](TwoSignsGeometry.lean) (`1,225` lines): projective plane $\mathrm{PG}(2, q)$ (`Point2 K`, `Line2 K`, `IsDualCodeword`, `wordSupp`, `symbolSet`) and the exact $(x, x^p)$ graph construction (`exists_dual_codeword_of_weight_d0`) achieving support size $2q - (q - p)/(p - 1)$.
  - [TwoSignsSyzygy.lean](TwoSignsSyzygy.lean) (`1,835` lines): formalization of `wordPoly`, the gradient syzygy $\nabla P = Q(X \times X^{[q]})$, and the invariant lift $Q = \mathrm{evalXZ}(L)$ in $U = \mathbb{F}_q[Y, Z]/(Y \cdot Z)$.
  - [TwoSignsDistance.lean](TwoSignsDistance.lean) (`2,662` lines): $\mathrm{GL}_3(K)$ pullback along marked lines, modulo-$q$ separation, nonvanishing binary crossing form $f_i \ne 0$, weighted homogeneous bivariate root bound, scale averaging, and the three headline theorems **`Gnomon.TwoSigns.plane_dual_min_weight_lower_bound`**, **`Gnomon.TwoSigns.plane_dual_two_symbols`**, and **`Gnomon.TwoSigns.plane_dual_min_weight_exact`**.
- [arxiv-2601.12451.R2.H1.lean](arxiv-2601.12451.R2.H1.lean) completes and machine-checks **`OMA.solution : H1`**, discharging the weight upper-bound branch `H1` of the formal reduction `R2` ([arxiv-2601.12451.R2.lean](../f97-cubics-and-koalabear-lemmas/lean/arxiv-2601.12451.R2.lean)) for Adriaensen's Cylinder Conjecture (`arXiv:2601.12451`, Conjecture 1.10).

## Contents and verification status

| Component | File | Status | What is proved |
|---|---|---|---|
| End-to-end planar minimum weight & two-symbol theorem (Part A) in Lean 4 | [TwoSignsCore.lean](TwoSignsCore.lean) · [TwoSignsGeometry.lean](TwoSignsGeometry.lean) · [TwoSignsSyzygy.lean](TwoSignsSyzygy.lean) · [TwoSignsDistance.lean](TwoSignsDistance.lean) · [TwoSignsPartA_lean.log](TwoSignsPartA_lean.log) | **Lean 4.33.0 + Mathlib** (`6,675` lines, `EXIT=0`, Std 3 axioms) | Complete end-to-end machine-checked proofs of `plane_dual_min_weight_lower_bound` ($(p-1)d \ge (2p-3)q+p$ and $d \ge 2q - h$ for every odd prime power $q = p^e$), `plane_dual_two_symbols` (exactly two opposite nonzero symbols for $q \ge p^2$ at $d \le 2q - h$), and `plane_dual_min_weight_exact` (exact lower bound + matching $(x, x^p)$ witness `exists_dual_codeword_of_weight_d0`). Zero `sorryAx`, zero warnings. |
| Planar minimum weight, bisecants & two-symbol theorem (prose) | [TwoSigns.md](TwoSigns.md) (Part A, §§1–3) | **Lean 4 end-to-end** (`plane_dual_min_weight_exact`, `plane_dual_two_symbols`) + **refereed written proof** | Companion mathematical exposition of Part A (including the bisecant characterization at equality). |
| Global $p$-power equality vector & collinearity | [TwoSigns.md](TwoSigns.md) (Part B, §§4–5) | **Independently refereed written proof** | Homogeneous $p$-power vector $L$ of degree $\delta \le h/2$ with $Q = c \det(X, X^{[q]}, L)^{p-2}$; collinearity of the smaller class for prime $e$ or $e = 4$. |
| All-dimensions point–$t$-flat distance | [AllFlats.md](AllFlats.md) | **Independently refereed written proof** | Exact minimum weight $q^{n-t-1}(2q - h)$ in $\mathrm{PG}(n, q)$ and $\mathrm{AG}(n, q)$ for all $1 \le t < n$, plus conditional hyperplane equality classification. |
| Cylinder upper bound `H1` in Lean 4 | [arxiv-2601.12451.R2.H1.lean](arxiv-2601.12451.R2.H1.lean) · [R2_H1.log](R2_H1.log) | **Lean 4.33.0 + Mathlib** (`EXIT=0`, Std 3 axioms) | Complete machine-checked proof of `UpperCylinder.lift_word` and `OMA.solution : H1` (zero `sorryAx`). |
| Finite parameter & graph verification | [check.py](check.py) · [check.log](check.log) | **Exact Python standard-library check** (`EXIT=0`) | Verifies the graph construction over $\mathbb{F}_p, \mathbb{F}_{p^2}$ ($p \in \{3,5,7,11\}$), $\mathbb{F}_{27}$, $\mathbb{F}_{125}$, and all parameter inequalities across $120$ odd prime powers. |

## Reproduce

Run the finite checks (Python 3.10+ standard library only):

~~~sh
python check.py
~~~

Compile the 4-file Lean `v4.33.0` + Mathlib Part A stack in order (with `build/` on `LEAN_PATH` alongside Mathlib `v4.33.0`; no custom dependencies):

~~~sh
elan run leanprover/lean4:v4.33.0 lean -o build/TwoSignsCore.olean TwoSignsCore.lean
elan run leanprover/lean4:v4.33.0 lean -o build/TwoSignsGeometry.olean TwoSignsGeometry.lean
elan run leanprover/lean4:v4.33.0 lean -o build/TwoSignsSyzygy.olean TwoSignsSyzygy.lean
elan run leanprover/lean4:v4.33.0 lean -o build/TwoSignsDistance.olean TwoSignsDistance.lean
~~~

`arxiv-2601.12451.R2.H1.lean` checks against Lean `v4.33.0` + Mathlib together with `OMAReductions.R_arxiv_2601_12451_R2` and `OMAStatements.S_arxiv_2601_12451`. See [TwoSignsPartA_lean.log](TwoSignsPartA_lean.log), [TwoSignsCore.log](TwoSignsCore.log), [R2_H1.log](R2_H1.log), and [check.log](check.log).

## Scope and prior work

- **Prior work explicitly credited:** The upper bound $2q - h$ and projective reduction are classical (Lavrauw–Storme–Van de Voorde 2008, 2010); see also De Boeck–Van de Voorde (`arXiv:2203.16129`), Csajbók–Longobardi–Marino–Trombetti (*Combinatorica* 2026), and Adriaensen (`arXiv:2601.12451`). We make no priority claim relative to concurrent unpublished manuscripts.
- **What is in Lean vs. on paper vs. open:** The entire unconditional Part A plane dual-code minimum-weight theorem (`plane_dual_min_weight_lower_bound`, `plane_dual_min_weight_exact`, and `plane_dual_two_symbols` across `TwoSignsCore.lean`, `TwoSignsGeometry.lean`, `TwoSignsSyzygy.lean`, `TwoSignsDistance.lean`) and the cylinder lift `OMA.solution : H1` (`arxiv-2601.12451.R2.H1.lean`) are machine-verified end-to-end in Lean `v4.33.0` + Mathlib (`[propext, Classical.choice, Quot.sound]`). Part B (§§4–5 collinearity and bisecant equality details) of `TwoSigns.md` and the higher-dimensional induction in `AllFlats.md` remain refereed paper proofs not yet formalized in Lean 4. Full classification of equality words for general composite $e \notin \{4\} \cup \text{primes}$, higher-codimension cylinder classification, and the second reduction subgoal `H2` of `R2` remain open.
