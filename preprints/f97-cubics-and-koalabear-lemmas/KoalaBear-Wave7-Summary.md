# Polynomial Transport (`Theorem A1`), Standalone Lean Lemmas, and Residual Obstructions for KoalaBear Reed–Solomon Proximity Gaps

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

## 1. Context and Prior Work

Recent work on Reed–Solomon list decoding and proximity gaps over KoalaBear ($p = 2^{31} - 2^{24} + 1$) includes:
- the public `better.codes` Lean 4 / ArkLib baseline at `69.93` bits (`ProtocolClaim 6993 151 479`);
- hidden-derivative and algebraic list-decoding frameworks of Jeronimo (arXiv:2609.05870) and Bafna–Chen–Potechin–Zeng–Zhang (arXiv:2609.08005);
- Hertner (`hexagon:2612.02408v1`, 15 December 2026), which cleared `70.14` bits on KoalaBear conditionally on its Appendix A.

We make **no claim of being the first above 70 bits on KoalaBear**. This note records the verified standalone Lean 4.36.0 lemmas (`IntegerIncidence.lean`, `FilteredMinors.lean`, `Koala7078_Bridge511To4099Cert.lean`) bundled in [lean/](lean/), together with our polynomial-transport theorem (`Theorem A1`) and the exact surviving obstruction discovered while reducing the `70.42/70.43`-bit target to a single atomic open lemma (`OpenLemmaBPP`).

## 2. Standalone Pure-Kernel Lean 4.36.0 Lemmas (`lean/`)

1. **`IntegerIncidence.lean`:** Exact integer incidence and combinatorial budget bounds verified in pure `Init` Lean 4.36.0.
2. **`FilteredMinors.lean`:** Filtered rank-minor stratification lemmas verified in pure `Init` Lean 4.36.0.
3. **`Koala7078_Bridge511To4099Cert.lean` (`Box₅`):** Exact certificate bridging the pole-multiplicity window $h \in [511, 4099]$ (`h ≤ 3052` core via `Box₅`), verified in pure `Init` Lean 4.36.0.

## 3. Polynomial Transport (`Theorem A1`: $3 \deg X \le D \deg S$) and Exact Frontier

Across the `70.42/70.43`-bit diagonal strip (`[1228..3901]`):
- **Proved and verified (`9/9` 2D + `4/4` 1D exact finite-field checks over $\mathbb{F}_{97}$, char-$p$-hardened for $p > D$):**
  - Order-3 polynomial transport: **$3 \deg X \le D \deg S$**;
  - Order-2 bound: $2 \deg X \le D \deg S_0$, with uniqueness of the 2D lift $X$ and char-$p$ Wronskian non-vanishing for all $D < p$;
  - 1D Curve Exact Equality: **$\deg X = \deg J^1 = \deg J^3$** (no factor of $D$).
- **Unconditionally closed across `[1228..3901]`:**
  - **100% of liftable 2D polynomial surfaces** (`259×–320×` below residual headroom);
  - **100% of non-integrable $\mathbb{P}^4_F$ surfaces ($\Omega \neq 0$)** (`15.6%–97.1%` of headroom).
- **Cleanly retired route (negative result):** Fourfold-contact `(FD)` is sound (`0` violations) yet fails to close `70.42/70.43` for two independent reasons: (i) pre-saturation regularity ceiling (`648,025` balanced vs. `410M` required, even at `B = 0` bad sites); (ii) live violation of `(FD-G)` on a genuine `ModelAt` coset (`Adv2_dic2_coset`, partial vertical collapse at 100% of sites for $d \ge 3$, `94,680 > 94,395` at $d = 7$).
- **Exact surviving obstruction (`OpenLemmaBPP`):** Excluding $2.73 \times 10^{17}$ genuine agreeing polynomials sitting as isolated 0D/1D solutions inside an **integrable, non-liftable** 2D differential surface — illustrated explicitly by Killer Family `K1` (prime-field RS coset list violating $\kappa^2(D/2)\delta_0$ by `4.29×` over $\mathbb{F}_{257}$) and Killer Family `K2` (char-$p$ $x^p$-integrable trapdoor $S = \{Z = 0, G_0 + x^p G_1 + x^{2p} G_2 = 0\}$ in $\mathbb{P}^4_F$).
