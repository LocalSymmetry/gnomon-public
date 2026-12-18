# Companion Note: Adaptive Incoming-Image Trie Terras Contraction and Kraft Mass Obstruction

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

This companion note records a structural refinement to the uniform-modulus `AlthoferTerras.lean` contraction theorem in [Althofer-Two-Player-3n1.md](Althofer-Two-Player-3n1.md), addressing how to bridge toward a machine-checked Density-1 certificate without uniform $2^{24}$–$2^{28}$ tables.

## 1. Backward-Density Incoming-Image Contraction (`A-TERRAS-ADAPTIVE`)

Naive forward averaging on a coarse state space mod $2^P$ is **unsound** when fine-bit output subcylinders map back into themselves (for example, the identity map on $x \equiv 1 \pmod 4$ and termination on $x \equiv 3 \pmod 4$ has naive coarse average $1/2$, predicting $2^{-t}$ decay while true survival stays $1/2$).

The sound adaptive formulation acts on **weighted transfer densities** in the **backward (incoming-image)** direction. Fix coarse potential precision $P$, positive integer potentials $w_i \in \mathbb{N}_{>0}$ on $\mathcal{S} = \mathcal{M} \times (\mathbb{Z}/2^P\mathbb{Z})^\times$, and a finite complete low-bit dyadic prefix tree $\mathcal{T}$ of variable leaf precisions $P \le m_\ell \le M$. Each forced-frontier affine edge $e: y = (a_e x + c_e)/2^{d_e}$ ($a_e > 0$ odd, $q_e = m_\ell - d_e \ge 1$) pushes normalized odd Haar measure via
$$
(f_e)_*(\mathbf{1}_{C_\ell}\,\mu) = 2^{-d_e}\,\mathbf{1}_{Y_e}\,\mu.
$$
If for every output mode $\tau$ and every odd $2$-adic integer $y$,
$$
\sum_{\substack{e:\, \tau_e = \tau \\ y \in Y_e}} 2^{-d_e} s_e^\theta\, w_{i(e)} \;\le\; \lambda\, w_{j(y, \tau)} \qquad (0 \le \lambda < 1),
$$
then $\mathcal{L}_\theta^t w \le \lambda^t w$, implying exponential decay $\overline{d}_{\mathrm{odd}}(B_t) \le \frac{2^{1-P}\sum_i w_i}{w_{\min}}\,\lambda^t \to 0$ (Density-1 exclusion) with exact pure-`Nat` verification via rational exponents $\theta = r/s$:
$$
U_e^s\,2^{d_e r} \ge B^s a_e^r, \qquad D \sum_{\substack{e:\, \tau_e = \tau \\ y \in Y_e}} 2^{L - d_e} U_e w_{i(e)} \le N B 2^L w_{j(y, \tau)} \qquad (0 < N < D).
$$
Unresolved high-$v_2$ tails carry exact geometric upper bounds in pure integer arithmetic, and the pointwise maximum over $y$ is certified cleanly on the finite **incoming-image trie** formed by the output cylinders $Y_e$.

## 2. Two Proved Obstructions Governing Search Design

1. **Kraft Deep-Mass Obstruction (`A-KRAFT`):** In any explicit finite dyadic prefix tree of $20{,}000$ leaves where $75\%$ of leaves terminate shallow, at most $5{,}000$ leaves remain for precision $m \ge 24$, covering at most $5{,}000 \cdot 2^{1 - 24} \approx 0.0596\%$ of odd Haar mass. Achieving Density-1 in a compact pure-`Init` Lean certificate therefore requires stronger unconditional forced-frontier cuts (or symbolic family lemmas) that contract stubborn residues well before precision $24$, rather than relying on raw deep splitting of a positive-density Seam slice.
2. **Stochastic Collatz Refinement Obstruction (`S-REFINE`):** For refinement-compatible additive martingale certificates on the stochastic $3n \pm 1$ process, any finite adaptive-precision certificate refines to a uniform certificate at its maximum leaf precision — so adaptive encoding compresses *table size* without bypassing the $\Omega(\sqrt{K}\,2^{0.013205\ldots K})$ lower bound on *maximum required precision*. Breaking that barrier requires changing the certificate family itself (e.g., variable-horizon block-stopping rules).
