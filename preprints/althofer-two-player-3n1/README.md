# Local forcing, semigroup structure, and a 60.6% Lean-verified exclusion cover for the two-player $3n \pm 1$ game

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

[Full paper](Althofer-Two-Player-3n1.md) · [Adaptive incoming-image trie note](Adaptive-Terras-Note.md) · [Stochastic Collatz companion note](Stochastic-Collatz-Frontier.md) · [Core Lean 4 modules](lean/) · [Verification logs](logs/) · [Citation](CITATION.cff)

In the two-player $3n \pm 1$ game introduced by Althöfer, Hartisch, and Zipproth (ACG 2023, LNCS 14528), players alternate moves on the positive odd integers $\mathbb{O} = \{1, 3, 5, \dots\}$ with terminal losing position $1 \in L$. From any odd $n \ge 3$, the active player chooses between the contracting move $S(n) = \operatorname{odd}(3n + \sigma(n)) < n$ and the expanding move $G(n) = (3n - \sigma(n))/2 > n$, where $\sigma(n) = +1$ for $n \equiv 1 \pmod 4$ and $\sigma(n) = -1$ for $n \equiv 3 \pmod 4$. Under Zermelo's retrograde partition $\mathbb{O} = W \sqcup L \sqcup D$, the open conjecture is that no draw positions exist ($D = \emptyset$).

We do **not** settle $D = \emptyset$ globally and make no prize claim. This preprint records a self-contained **pure Lean 4 (`v4.36.0`, `Init` only, zero Mathlib, zero `sorry`, zero `native_decide`)** structural and certificate library establishing:

1. **The Grand Trichotomy of $\mathbb{O}$** (`AlthoferGame.lean`, `AlthoferTrichotomy.lean`): every odd $n \ge 3$ ($S(n) \ge 3$) falls exclusively into Pillar 1 ($SG(n) = GS(n)$, density $3/8$), Pillar 2 ($S^2(n) = SG(n)$, density $3/8$), or the High-$v_2$ Seam ($16 \mid 3n + \sigma(n)$, density $2/8$), together with the Diamond-Rail, 3-Diamond `D`-Escalator, and Double-`S` `L`-Barrier lemmas.
2. **Global Escalator Reduction & High-$v_2$ Seam Escape** (`AlthoferBackward.lean`, `AlthoferSeam.lean`): `pureDW_non_escalator_implies_no_draws` reduces global $D = \emptyset$ to unconditional Pure-DW ($x \in D \implies S(x) \in D$, with no minimality assumption) on non-escalator residues $y \not\equiv \pm 1 \pmod{64}$; `AlthoferSeam.lean` proves 100% of the High-$v_2$ Seam exits the Seam in one $G$-step and reduces to Mode-`DW` on depth-$\le 2$ $G$-children independent of $v_2(3n \pm 1)$.
3. **Pure-`Nat` Althöfer–Terras Branching Transfer-Matrix Theorem** (`AlthoferTerras.lean`, axioms `[propext, Quot.sound]` only): proves that any sound unconditional forced-frontier cover at modulus $2^M$ with exact integer Collatz–Wielandt spectral bound $N < D$ implies $O((N/D)^t)$ exponential decay to density 1, accompanied by unconditional global covers (`AlthoferForcedDescentCover.lean` `29.8950% > 2/7`, `AlthoferPureDGCover.lean` `11.3373%`, `AlthoferPureDWFastCover.lean` `7.3212%` — all with zero `< n_0` hypothesis!).
4. **`> 60%` Universal $\min(D)$-Exclusion Cover** (`AlthoferSixtyCover.lean`, `AlthoferMod9.lean`): certifies `16,416` structurally disjoint $(2, 9)$-adic progressions covering **`178,742 / 294,912 = 89,371 / 147,456 = 60.6086% > 3/5`** of all odd $n \ge 9 \cdot 2^{17}$ (`strictly_over_three_fifths`, building on the `41.80%` 2-adic cover in `AlthoferMinDCover.lean` and the `50.15%` $(2,3)$-adic cover in `AlthoferHalfCover.lean`).
5. **Companion Finite Frontier for Stochastic Collatz** (`Stochastic-Collatz-Frontier.md`, `height_bound.py`): exact two-sided common-quotient cutoffs `K* = 42..91` for 8..24 residual bits, giving a `> 31.9354%` per-start absorption guarantee for all odd starts below $2^{64}$ (alongside `> 80.0709%` below $2^{32}$) and an $\Omega(\sqrt{K}\,2^{0.013205\ldots K})$ precision lower bound for straight uniform-depth induction.

## Reproduce

All 15 core Lean modules live in [lean/](lean/), and the 184 sharded certificate part files (`*Part*.lean`, 42.4 MB uncompressed) are archived in [lean/certs-parts.tar.gz](lean/certs-parts.tar.gz) (6.80 MB). Zero external packages beyond Lean `v4.36.0` are needed.

To verify the 8 core structural and theorem modules directly (no decompression needed):

~~~sh
cd lean
mkdir -p build
for m in AlthoferGame AlthoferTrichotomy AlthoferCertChecker AlthoferFastChecker AlthoferBackward AlthoferTerras AlthoferSeam AlthoferMod9; do
  LEAN_PATH=build elan run leanprover/lean4:v4.36.0 lean -o build/$m.olean $m.lean
done
~~~

To verify all 7 sharded cover modules (including `AlthoferSixtyCover.lean`, `AlthoferHalfCover.lean`, and `AlthoferForcedDescentCover.lean`), unpack `certs-parts.tar.gz` into `lean/`, compile each `*Part*.lean` into `build/`, and compile the corresponding top-level cover file with `LEAN_PATH=build`. See [logs/core_local_replay.log](logs/core_local_replay.log) and the per-module `#print axioms` transcripts in [logs/](logs/).

For the Stochastic Collatz height calculation:

~~~sh
python height_bound.py 24 91 64
~~~

## Scope and prior work

- **Prior work:** The two-player $3n \pm 1$ game and its $D = \emptyset$ conjecture are due to Ingo Althöfer, Michael Hartisch, and Zipproth (ACG 2023, LNCS 14528). The branching stopping-time density method adapts classical Collatz density arguments (Terras 1976; Everett 1977) to two-player Zermelo forcing.
- **What is in Lean vs. empirical vs. open:** All 15 modules (199 `.lean` files, `27,858` disjoint certificate clauses, `60.61%` $\min(D)$ exclusion, `29.90%` unconditional forced descent, `AlthoferSeam`, `AlthoferBackward`, `AlthoferTerras`) are verified in Lean 4.36.0's pure kernel with standard axioms only (`[propext, Quot.sound]` for the Terras contraction & Seam theorems; no `native_decide`). The deeper PySAT curves (`100/100` extinction at depth `36` forward / `34` bidirectional; exact symbolic crossing `M* = 24` and `0.8246 ± 0.0782` at `M = 28`) are empirical studies documented in [Althofer-Two-Player-3n1.md](Althofer-Two-Player-3n1.md). Plugging an adaptive `M = 24..28` cover into `AlthoferTerras.terras_exponential_decay_bound` for a machine-checked Density-1 theorem, and eliminating measure-zero escaping draw rays to settle $D = \emptyset$ globally, remain open.
