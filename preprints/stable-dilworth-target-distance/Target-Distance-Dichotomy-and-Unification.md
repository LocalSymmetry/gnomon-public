# Target-Distance Complexity Dichotomy, Equivariant Legal-Mask Unification, and Multi-Anchor Attention Certificates

**Working draft under review · LocalSymmetry / Gnomon · 17 December 2026**

This companion note extends [Stable-Dilworth-Target-Distance.md](Stable-Dilworth-Target-Distance.md) with three structural theorems established during follow-up analysis:

1. **A sharp P vs. NP-Hardness Dichotomy for Saturated-Core Target Distance $q_*(b; \ell)$**, proving that while the saturated core $S_*$ is computable in polynomial time (and graphic bipolar catalogs reduce to exact minimum cut $\lambda_G(a, b)$), general linear-catalog target distance is **NP-hard** (via an explicit `MAX-CUT` reduction) and incurs an **exponential rank-oracle lower bound**.
2. **Group-Equivariant Legal-Mask Unification**, connecting submodular orbit-lattice cuts to representation-theoretic stabilizer and socle obstructions.
3. **Multi-Anchor Nonnegative Cross-Anchor Ridge `MMA` Certificates**, supplying explicit uniform distortion bounds addressing the single-anchor `MMA.6` failure observed on GPT-2 layers 5 and 10.

---

## 1. Exact P vs. NP-Hardness Dichotomy for $q_*(b; \ell)$

Recall that for a catalog $\mathcal{W} = \{W_i\}_{i \in E}$ with row budgets $b = (b_i)_{i \in E}$, $F_b(R) := b(R) - r(R)$ has a unique largest maximizer $S_*$ (the **saturated core**), and the target-relative critical exponent / generic erasure distance for target $\ell \in W(S_*)$ is
$$
q_*(b; \ell) = 1 + F_b(S_*) - \max_{\substack{R \subseteq S_* \\ \ell \notin W(R)}} F_b(R).
$$

### Theorem 1 (Tractability of $S_*$ and Graphic Catalogs vs. General NP-Hardness)
1. **Polynomial-Time Saturated Core (`Q-CORE-POLY`):** For any finite linear catalog given by a rank oracle, $S_*$ is computed in polynomial time by a single perturbed submodular minimization (minimizing $r(R) - (b(R) + \varepsilon |R|)$ for $0 < \varepsilon < 1/(|E|+1)$).
2. **NP-Hardness in General (`Q-NP-HARD`):** Computing $q_*(b; \ell)$ (equivalently $\max_{R \subseteq S_*, \ell \notin W(R)} F_b(R)$) is **NP-hard over every field $\mathbb{F}$**, already when $G$ is trivial, every $W_i$ is $1$-dimensional, every $b_i = 1$, all catalog lines are distinct, and $S_* = E$.
   - *Proof (Exact `MAX-CUT` reduction):* Given a simple graph $H = (V_H, E_H)$ on $n$ vertices and $m$ edges, set $L = m + 1$ and form a vector space with basis $e_0$, $e_i$ ($i \in V_H$), and $z_{ij}$ ($i \in V_H, 1 \le j \le L$), with target $\ell = e_0$. For each vertex $i$ and $1 \le j \le L$, include the three lines $z_{ij},\; z_{ij} + e_i,\; z_{ij} + e_i - e_0$. For each oriented edge $i \to k \in E_H$, include $e_i - e_k + c e_0$ for $c \in \{1, -1\}$ ($s = 1$ if $\operatorname{char}\mathbb{F} = 2$, else $s = 2$). Then $N = 3Ln + sm$, $S_* = E$, and by hyperplane duality $q_*(b; \ell) = N - \max_{\varphi(e_0) = 1} \#\{v : \varphi(v) = 0\}$. Writing $x_i = \varphi(e_i)$ and $u_{ij} = \varphi(z_{ij})$, each vertex gadget contributes at most $2L$ zeros when $x_i \in \{0, 1\}$ and at most $L$ when $x_i \notin \{0, 1\}$. Since $L = m + 1$ exceeds all $m$ possible edge-gadget zeros combined, every maximizer has $x_i \in \{0, 1\}$, where an edge gadget vanishes if and only if $x_i \ne x_k$. Thus
     $$
     q_*(b; \ell) = L n + s m - \operatorname{MaxCut}(H). \qquad \square
     $$
   - Verified exhaustively across $K_3, C_4, C_5, K_{2,3}, K_4$ over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$ in [verify_maxcut_hardness.py](verify_maxcut_hardness.py) ([verify_maxcut_hardness.log](verify_maxcut_hardness.log)).
3. **Exponential Rank-Oracle Lower Bound (`Q-ORACLE-LB`):** Independent of $\mathrm{P} \ne \mathrm{NP}$, exact computation of $q_*(b; \ell)$ in the black-box matroid rank-oracle model requires exponentially many queries (hiding a single target-avoiding circuit inside a uniform-rank family).
4. **Tractable Graphic Subclass (`Q-GRAPHIC`):** When $\mathcal{W}$ is a bipolar graphic edge-difference catalog on $G = (V, E)$ with capacities $b_e$ targeting $\ell = e_a - e_b$, $q_*(b; \ell)$ equals the exact capacitated $a\text{–}b$ minimum cut $\lambda_G(a, b)$ and is computable in polynomial time by standard max-flow. Thus the EEG bipolar montage identity (`EEG.1`) sits strictly inside a tractable island of an otherwise NP-hard algebraic problem.

---

## 2. Group-Equivariant Legal-Mask Unification

When a finite symmetry group $G$ acts linearly on the ambient space and permutes the catalog $\mathcal{W}$:
- **Orbit-Cut Submodularity (`G-ORBIT-CUT`, `G-DILWORTH`):** For $G$-invariant budgets $b$, invariant legal-budget feasibility needs only orbit-union cuts, and invariant intersecting-submodular Dilworth truncations remain $G$-invariant and submodular (note: truncation and orbit aggregation do not commute in general).
- **Equivariant Realizability Obstructions (`G-BLOCK`, `G-SOCLE`):** Orbit-cut budgets alone do **not** characterize $G$-equivariant realizability of linear probes. In split semisimple characteristic ($\operatorname{char}\mathbb{F} \nmid |G|$), equivariant injectivity reduces by Schur's Lemma to multiplicity-space rank conditions on each isotypic block (`G-BLOCK`, connecting directly to `BlocksCriterion.lean` and `SwitchingMasks.lean`); in modular characteristic, injectivity is controlled by the socle criterion (`G-SOCLE`).
- **Equivariant Target Distance (`G-PACKET`):** Restricting the ordinary $+1$ saturated-core formula to $G$-invariant subsets can fail; the exact equivariant packet target distance is governed by normalized $G$-invariant annihilators.

---

## 3. Multi-Anchor Nonnegative Cross-Anchor Ridge `MMA` Certificate

To address the live GPT-2 L5/L10 failure of single-anchor `MMA` (`MMA.6`), replace a single anchor query $q_0$ by an anchor codebook $\{q_1, \dots, q_M\}$ covering the active query domain with radius $\varepsilon$ under the induced attention metric and **nonnegative** compressed value weights $w_j \ge 0$ (critical: signed weights allow unbounded cancellation blowup):
- **Global Derivative & Curvature Bounds (`MMA-COVER`):** For softmax attention over keys bounded by $\|k_i\| \le K$ and values bounded by $\|v_i\| \le V$, nonnegative summary weights yield uniform first- and second-order Lipschitz/Hessian bounds in $K \varepsilon$. Matching zeroth- and first-order moments at every anchor $q_a$ guarantees uniform worst-case output error $O(V (K \varepsilon)^2)$ across the entire covered query domain.
- **Cross-Anchor Ridge Residual Certificate (`MMA-HYBRID`):** Fitting nonnegative weights via cross-anchor ridge regression directly bounds worst-case attention distortion in terms of the measurable anchor value residual, anchor Jacobian residual, and covering radius $K \varepsilon$, giving a falsifiable pre-flight diagnostic protocol for deep transformer layers (measuring $K \varepsilon$, normalization safety, and anchor Jacobian residuals prior to downstream evaluation).
