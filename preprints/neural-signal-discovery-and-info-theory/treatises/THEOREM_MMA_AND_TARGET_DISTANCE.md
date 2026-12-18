# Track 1 Consolidated Construction Theorems (`MMA`, Target Distance, Signed Nuisance-Null, Attention Foundations)

Exact mathematical specification frozen prior to executing `construction_lab.py` (derived in Round 3, [round3_response.md](round3_response.md)).

---

## 1. Attention Retrieval Foundations (`T1.1–T1.6`)

- **`[PROVED THEOREM T1.1]` Linear Query-Independent Memory Lower Bound:** For $V \sim \mathcal{N}(0, I_L)$, uniform query $J \in \{1,\dots,L\}$, and rank-$r$ query-independent linear compression $M = B V$ ($B \in \mathbb{R}^{r\times L}$), $\inf_f \mathbb{E}[(V_J - f(M, J))^2] = 1 - \operatorname{rank}(B)/L \ge 1 - r/L$.
- **`[PROVED THEOREM T1.2]` Nonlinear Bounded-Memory Lower Bound (Fano):** For $L$ independent unbiased bits compressed to $B$ bits before knowing $J$ with average decoding error $\epsilon$, $B \ge L[1 - h_2(\epsilon)]$.
- **`[PROVED THEOREM T1.3]` Margin-Controlled Retrieval & Exact Length Crossover:** If $s_j - s_i \ge \Delta > 0$ for $i \neq j$ and $\|v_i\| \le V$, softmax attention $A(q) = \sum_i p_i v_i$ ($p_i \propto e^{\beta s_i}$) obeys
  $$1 - p_j \le \frac{(L-1)e^{-\beta\Delta}}{1 + (L-1)e^{-\beta\Delta}}, \qquad \|A(q) - v_j\| \le 2V(L-1)e^{-\beta\Delta}.$$
  For equal distractors and independent $N(0,1)$ scalar values, $p_j < 1/2 \iff L > 1 + e^{\beta\Delta}$, and exact conditional MSE is
  $$\mathbb{E}[(A - v_j)^2] = \frac{L}{L-1}(1 - p_j)^2.$$
- **`[PROVED THEOREM T1.4]` Logarithmic Random-Address Dimension:** $L$ independent Rademacher keys $k_i \in \{\pm 1/\sqrt{d}\}^d$ achieve pairwise margin $\ge 1/2$ with probability $\ge 1-\delta$ whenever $d \ge 8\log(L(L-1)/(2\delta))$.
- **`[PROVED THEOREM T1.5]` Bayes-Optimal Gaussian-Address Posterior:** For uniform $J$ and noisy query $Q = k_J + \xi$ ($\xi \sim \mathcal{N}(0, \sigma^2 I)$) with equal-norm keys, $\mathbb{E}[v_J \mid Q=q, \mathcal{M}] = \operatorname{softmax}(q K^\top / \sigma^2) V$.
- **`[PROVED THEOREM T1.6]` Residual Fiber & Parent-Alignment Preservation:** For $M(x) = x + F(x)$ with $L_F < 1$, $(1-L_F)\|x-y\| \le \|M(x)-M(y)\| \le (1+L_F)\|x-y\|$. For unit $u$ with $u^\top w_* = \alpha > 0$ and update $\|\Delta u\| \le \delta < \alpha$, the normalized updated parent retains alignment $\ge (\alpha - \delta)/(1 + \delta) > 0$, preserving SwiGLU negative escape curvature
  $$|\mathcal{J}''(0)| \ge 6 c_2 \frac{\alpha - \delta}{1 + \delta}.$$

---

## 2. Moment-Matched Attention Memory (`MMA.1–MMA.7`)

For a cache block $\{(k_i, v_i)\}_{i=1}^m$ (with $1/\sqrt{d_k}$ absorbed into $k_i$), define $Z(q) = \sum_{i=1}^m e^{q^\top k_i + b_i}$ and $F(q) = \sum_{i=1}^m \pi_i(q) v_i$. At anchor $q_0$, let $\pi_i = e^{q_0^\top k_i + b_i}/Z(q_0)$, $\bar k = \sum_i \pi_i k_i$, $\bar v = \sum_i \pi_i v_i$, and $C_{vk} = \sum_i \pi_i (v_i - \bar v)(k_i - \bar k)^\top$.

- **`[PROVED THEOREM MMA.1]` Local Attention Measurements:** $\nabla_q \log Z(q_0) = \bar k$, $F(q_0) = \bar v$, and $J_F(q_0) = C_{vk}$.
- **`[PROVED THEOREM MMA.2]` Exact First-Order Virtual-Slot Price & Simplex SVD Construction:** Any $b$-slot virtual cache $(k'_j, v'_j, \gamma_j)_{j=1}^b$ obeys $\operatorname{rank} J_{\widehat F}(q_0) \le b - 1$ and
  $$\min \|J_F(q_0) - J_{\widehat F}(q_0)\|_F^2 = \sum_{i \ge b} \sigma_i(C_{vk})^2, \qquad b_{\min} = 1 + \operatorname{rank}(C_{vk}).$$
  The exact minimum is attained with **zero trainable parameters** by taking rank-$r$ SVD $C_r = U_r \Sigma_r V_r^\top$ ($r = \min\{b-1, \operatorname{rank} C_{vk}\}$), $B_v = U_r \Sigma_r^{1/2}$, $B_k = V_r \Sigma_r^{1/2}$, centered isotropic simplex frame $s_1,\dots,s_b \in \mathbb{R}^r$ ($\frac{1}{b}\sum s_j = 0, \frac{1}{b}\sum s_j s_j^\top = I_r$), and
  $$k'_j = \bar k + B_k s_j, \qquad v'_j = \bar v + B_v s_j, \qquad \gamma_j = \log Z(q_0) - \log b - q_0^\top k'_j.$$
- **`[PROVED THEOREM MMA.3]` Equal-Slot Separation Over All Subsets:** On $k = v = (-2, -1, 1, 2)$ at $q_0 = 0$, $J_F(0) = 2.5$; every zero-mean 2-token subset yields Jacobian $ab \in \{1, 2, 4\} \neq 2.5$, while 2 MMA virtual slots $k'_j = v'_j = \pm\sqrt{2.5}$ match all four local measurements identically at equal decoding arithmetic.
- **`[PROVED THEOREM MMA.4]` First- vs Second-Order Local Crossover:** For $\delta = q - q_0$,
  $$\|F(q) - \widehat F(q)\| \le \sigma_b(C_{vk})\|\delta\| + (V K^2 + V' K'^2)\|\delta\|^2, \qquad |\log Z(q) - \log\widehat Z(q)| \le \frac{1}{2}(K^2 + K'^2)\|\delta\|^2.$$
  Centroid merging incurs $O(\|\delta\|)$ error; rank-sufficient MMA incurs $O(\|\delta\|^2)$ error.
- **`[PROVED THEOREM MMA.5]` Optimal Multi-Block Slot Allocation:** Minimizing $\sum_{g=1}^G \omega_g \sum_{i \ge b_g} \sigma_{gi}^2$ subject to $b_g \ge 1, \sum_g b_g = B$ is globally solved by assigning 1 slot per block plus the $B - G$ largest marginal gains $\{\omega_g \sigma_{gi}^2\}_{g, i \ge 1}$.
- **`[PROVED THEOREM MMA.6]` Global Impossibility Boundary:** Preserving $Z(q) = \sum_i a_i e^{q^\top k_i}$ identically on any open set requires retaining all distinct keys with identical combined masses.
- **`[PROVED THEOREM MMA.7]` Target-Restricted Slot Price:** Preserving $(\log Z, \nabla\log Z, F)$ and restricted Jacobian $P^\top J_F(q_0) U$ (orthonormal $P, U$) requires exactly $1 + \operatorname{rank}(P^\top C_{vk} U)$ virtual slots.

---

## 3. Nuisance-Null Signed Attention & Equivariant Neural Correctors (`N.1–N.5`)

- **`[PROVED THEOREM N.1–N.2]` Positivity Obstruction & Signed-Role Recovery:** For $y_i = b + s_i x + \epsilon_i$ ($s_i \in \{\pm 1\}, x \in \{\pm 1\}$), every single positive softmax pool has $\sup_{b,x}(f(y)-x)^2 \ge 1$; segmented opposite-role softmax $f_{\mathrm{signed}}(y) = \frac{1}{2}(\sum p_i^+ y_i - \sum p_i^- y_i)$ recovers $x$ identically for all $b$ with minimum-variance weights $p_i^\pm \propto \sigma_i^{-2}$.
- **`[PROVED THEOREM N.3–N.4]` Complete Nonlinear Equivariant Parameterization:** For $y = F x + \epsilon$, $F^\top w_0 = c$, $R = I - F F^\dagger$, a predictor satisfies exact translation equivariance $f(y + F a) = f(y) + c^\top a$ for all $y, a$ **if and only if** $f(y) = w_0^\top y + g(R y)$ for some $g$.
- **`[PROVED THEOREM N.5]` Exact Criterion for Neural Improvement Over BLUE:** With BLUE weights $w_0 = \Sigma^{-1} F (F^\top \Sigma^{-1} F)^\dagger c$, the optimal nonlinear correction is $g^*(R\epsilon) = -\mathbb{E}[w_0^\top \epsilon \mid R\epsilon]$ with risk reduction $\mathbb{E}[\mathbb{E}[w_0^\top \epsilon \mid R\epsilon]^2]$. For **Gaussian** $\epsilon \sim \mathcal{N}(0, \Sigma)$, $R\epsilon \perp w_0^\top \epsilon \implies g^* \equiv 0$ identically (exact negative control!).

---

## 4. Target Erasure Distance & Graph Measurement Synthesis (`P.1–P.4`, `EEG.1`)

- **`[PROVED THEOREM P.1–P.2]` Target Erasure Distance = Critical Moment Exponent:** Under the Round 2 independent Gaussian family catalog, $d_\ell(A_b) := \min_{\ell^\top v \neq 0}|\operatorname{supp}(A_b v)| = q_*(b;\ell)$ almost surely, and adversarial individual row-erasure pricing collapses to
  $$q_{*,s}(b;\ell) = \max\{q_*(b;\ell) - s,\; 0\}, \qquad \mathbb{E}[\kappa_s(A,\ell)^p] < \infty \iff q_*(b;\ell) > s + p.$$
- **`[PROVED THEOREM P.3–P.4]` Graph Edge Connectivity & Equal-Channel Separation:** For edge observations $y_e = g_e(x_i - x_j) + \xi_e$ and contrast $x_a - x_b$, $q_*(b; e_a - e_b) = \lambda_G(a, b)$. On two parallel internally disjoint paths (lengths 2 and 4) with 12 total channels, uniform allocation `(2,2; 2,2,2,2)` has $q_* = 4 \implies q_{*,2} = 2 \implies \mathbb{E}[\kappa_2^2] = \infty$, whereas target-priced `(4,4; 1,1,1,1)` has $q_* = 5 \implies q_{*,2} = 3 \implies \mathbb{E}[\kappa_2^2] < \infty$ at identical channel count and arithmetic.
- **`[PROVED THEOREM EEG.1]` Zero-Sum Contrast Recoverability on Surviving Graphs:** A zero-sum contrast $\ell^\top x$ is recoverable from surviving bipolar graph $G$ **if and only if** $\sum_{i \in C} \ell_i = 0$ for every connected component $C$ of $G$.

---

## 5. Equal Storage & Decoding FLOPs Accounting Contract (for `MMA` Benchmarks)

To prevent unfair comparisons in the GPU trace pilot, every KV compressor must report **exact retained bytes per head per layer** and **exact decoding dot-product count per token**:
- Standard retained slot (no bias): $(d_k + d_v)$ floats (`fp16`/`fp32`).
- Virtual / biased slot (`MMA`, Mass-Corrected Centroid, Attention Matching): $(d_k + d_v + 1)$ floats (1 extra scalar logit bias $\gamma_j$; e.g., at $d_k = d_v = 64$, overhead is `1 / 128 = 0.78%` — explicitly accounted for in retained bytes!).
- Decoding arithmetic per slot per head: $d_k$ multiply-adds + $1$ bias add (optional) + $1$ `exp` + $d_v$ value multiply-adds.
- Compression-time wall-clock (SVD/NNLS/OLS) is measured and reported separately to compute the continuation-length amortization break-even point.
