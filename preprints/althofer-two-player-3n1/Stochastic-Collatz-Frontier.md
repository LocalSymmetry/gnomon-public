# Companion Note: Finite Frontier for the Stochastic $3n \pm 1$ Process

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

From any positive odd integer $n$, flip a fair coin for the sign $\pm 1$ independently at each step and replace $n$ by $\operatorname{odd}(3n \pm 1)$. Write $q(n)$ for the probability of eventually reaching $1$.

## 1. Exact Two-Sided Common-Quotient Cutoffs ($8$–$24$ Residual Bits)

For the common-quotient additive martingale certificate with single-step reward capped at $24$, coupling the two branches $(3n+1, 3n-1)$ through their shared odd quotient raises the optimal feasible cutoff $K^*$ at every tested residual bit precision, with matching verified lower witnesses (nonnegative table) and upper obstructions (forcing a negative entry at $K^* + 1$ for every real-valued table in this class):

| Residual bits | Separate (40 sweeps) | Joint (40 sweeps) | **Exact maximum $K^*$ (joint)** | Last feasible minimum ($\times 10^{-6}$) | Next depth ruled out at $w$ | Upper value there ($\times 10^{-6}$) |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 36 | 42 | **42** | 7,377 | 209 | −31,676 |
| 10 | 42 | 46 | **46** | 27,073 | 131 | −6,342 |
| 12 | 49 | 53 | **53** | 38,102 | 1,683 | −497 |
| 16 | 63 | 71 | **71** | 16,647 | 36,547 | −42,814 |
| 18 | 71 | 77 | **77** | 5,655 | 167,123 | −22,919 |
| 20 | 77 | 82 | **82** | 9,248 | 598,441 | −30,438 |
| 22 | 80 | 85 | **85** | 63,435 | 4,144,289 | −4,025 |
| **24** | 85 | 90 | **91** | 32 | 4,141,905 | −27,999 |

## 2. Per-Start Absorption Guarantees

Applying optional stopping to the verified 24-bit lower witness at cutoff $K^* = 91$ yields
$$
q(n) \ge 1 - \frac{\log_2 n - V(n)}{\log_2(2^{93} - 1)}.
$$
Minimizing $V(n)$ over all reachable signed residuals for odd starts $n < 2^{64}$ gives $V(n) \ge 0.699982$ (checked in integer arithmetic by `python height_bound.py 24 91 64`, recorded in [height64.json](height64.json)), giving:
- **Every odd start $n < 2^{64}$ satisfies $q(n) > 31.9354\%$** (a rigorous per-start lower bound, up from $18.98\%$ without common-quotient coupling).
- On the smaller interval $n < 2^{32}$, the separate fractional-power supermartingale certificate remains sharper, giving **$q(n) > 80.0709\%$** for every odd start below $2^{32}$.

## 3. Exponential Precision Barrier for Straight Uniform-Depth Induction

A family of starts imitating $w = -3^{-m}$ in binary forces a large payment along paths encountering the singular class $w = -1/3$ at depth $1$, yielding an asymptotic representation lower bound
$$
\Omega\!\left(\sqrt{K}\,2^{0.0132053376\ldots\,K}\right)
$$
(requiring at least $1{,}462$ bits at depth $500$ and $191{,}010$ bits at depth $1{,}000$). This bounds the uniform-depth additive certificate strategy rather than absorption itself, and parallels the adaptive variable-depth cover mechanism identified in the deterministic two-player $3n \pm 1$ game.
