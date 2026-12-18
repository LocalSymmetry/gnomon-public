# GNOMON OPERATOR-QUOTIENT QUANTIZATION & ARCHITECTURE EFFICIENCY THEORY (v2 — Audited Revision)
## Quotient Geometry, Conditional Schur Pricing, and Operator-Aware Repair for Sub-4-Bit LLMs, KV Compaction, and Hybrid Recurrent Models

**Date:** 18 December 2026 (v2 revised after independent technical audit)  
**Companion Machine-Verified Lean 4.33.0 Backbone (`[T1: LEAN]`, `EXIT=0`, 0 warnings, 0 `sorryAx`, `[propext, Classical.choice, Quot.sound]`):** `lean/OperatorQuotientQuant.lean` (`1,036` lines, 12 theorems) · `lean/OperatorQuotientExtras.lean` (`153` lines, 4 theorems) · `lean/OperatorQuotientV2.lean` (`984` lines, 17 theorems: `L1`, `L2 / Q.8`, `L3 / Q.9`, and Mechanisms 1–5) · `logs/OperatorQuotientQuant_lean.log` · `logs/OperatorQuotientV2_lean.log`  
**Companion FP64 Numerical Verification (`[T4: FP64-NUMERICAL]`):** `code/verify_quantization_theory.py` · `results/verification_results.json` · `code/verify_radial_swiglu_mlp.py` · `results/radial_swiglu_results.json` · `code/verify_v2_theorems.py` · `results/verification_v2_results.json` (`< 1e-12` FP64 tolerance, zero GPU use)  
**Companion Preregistration + Amendment:** `PREREGISTRATION_GQQ_AND_GQA_EB.md`  
**Epistemic Ledger:** Machine-checked algebraic/spectral theorems are tagged **`[T1: LEAN]`**, analytic/asymptotic derivations **`[T2/T3: ANALYTIC]`**, FP64 numerical verifications **`[T4: FP64-NUMERICAL]`**, prior live GPU observations from our companion `Qwen/Qwen3-4B` KV-compaction and weight-quantization baselines **`[T5: EMPIRICAL]`**, and untested LLM claims **`[PREREGISTERED — NOT YET GPU-CONFIRMED]`**.

---

## UNIFYING PRINCIPLE & EXECUTIVE THESIS

> **Core Principle (v2 Revision):** *Compression should minimize the downstream-visible innovation of an operator after quotienting away exact architectural realization freedoms and conditioning on the continuous and discrete degrees of freedom that remain available to repair the error.*

Three nested geometries govern deployment-grade model compression:
1. **Quotient geometry ($\ker J_F(\theta)$):** Exact zero-FLOP realization freedoms (`V–O` $\mathrm{GL}_{d_v}$ bridges, `RMSNorm` fan-out diagonals covering `64.95%` of Qwen3-4B linear weights, `SwiGLU` neuron permutations $\Pi$ + diagonals $D$, post-QK-Norm RoPE-pair scaling, and compatible residual/recurrent gauges) do not change the unrestricted rate–distortion function, but **dramatically alter the distortion of restricted, hardware-compatible packed quantizers $\mathcal{C}_R$**.
2. **Conditional geometry (Schur-complement pricing):** Once compensation is active (`1D/2D GPTQ`, asymmetric teacher targeting `L1`, `V-first → O-asymmetric`, zero-cost constrained scale refitting, and compacted KV value/mass fitting), the true price of an error $e_a$ is the Schur complement $K_{aa} - K_{ab} K_{bb}^{-1} K_{ba}$ — NOT the raw marginal variance. Because **Theorem Q.3** (Balanced-Hadamard) optimizes *marginal* risk while **Theorem Q.2** (GPTQ) pays for *conditional Schur pivots*, optimizing their composition yields **Theorem Q.8 (`Balanced-GMD`)**, strictly improving the compensated surrogate floor by $(\mathrm{AM}(\sigma)/\mathrm{GM}(\sigma))^2$.
3. **Operational geometry ($J_F^\top G J_F$):** Downstream-visible task distortion determines which errors actually hurt real language models (e.g., on `Qwen/Qwen3-4B` `[T5]`, `L06.down_proj` accounts for `40.02%` of raw-basis `D3` while the other 35 `down_proj` matrices average `0.283×` model average; and in KV compaction, log-partition error only matters through attention-output contrast $r^2(1-r)^2 \|u - v\|_Q^2$).

**Epistemic Guardrail (v2 Revision):** Earlier v1 text claimed an additive four-term decomposition leaving "1.0–2.5+ bpw" recoverable over GGUF/QTIP. We **withdraw that additive claim**: cell shaping, incoherence, clipping, vector codebooks, and gauges overlap, and high-rate Gaussian formulas omit finite-bit reverse water-filling and clipping. All end-to-end LLM rate gains must be measured directly on actual packed checkpoints (including any untied-head and metadata bytes!).

---

## SECTION 1 — PRIOR-ART BOUNDARIES & EXPLICIT CREDITS

We position Gnomon strictly as a **unified, deployment-oriented framework for gauge-constrained, operator-weighted quantization**, crediting every mathematical and ML precedent accurately:

| Prior Work | What They Own (Explicitly Credited) | Exact Positioning / Remaining Opportunity in Gnomon |
|---|---|---|
| **Mullis–Roberts (1976), Hwang (1977), Moore (1981)** | Balanced realizations & minimum-roundoff-noise state-space digital filters. | Precedent for the algebraic balanced realization; Gnomon applies regularized/compensated variants (`Q.3`, `Q.8`, `L2e`) to exact Transformer/GQA/DeltaNet bridges. |
| **Cavazza et al. (2018), Mianjy–Arora–Vidal (2018)** | Dropout-induced nuclear-norm variational factorizations ($\sum \|a_j\|^2 \|b_j\|^2 \ge \|AB\|_*^2 / d$). | Precedent for the channel-risk nuclear-norm lower bound; Gnomon integrates it with exact architectural gauges and compensated discrete quantizers. |
| **Jiang–Hager–Li (2005)** | Geometric-Mean Decomposition (GMD) & equal-diagonal triangular factorization (MIMO). | Precedent for constructive $R_{\mathrm{GMD}}$; **Theorem Q.8** applies it to equalize GPTQ conditional Schur pivots inside a balanced bridge. |
| **GGUF / `llama.cpp` (`K-quants`, `IQ2..IQ4`, `imatrix`, Unsloth Dynamic 2.0)** | Hardware-ready super-block formats, importance-weighted nonuniform codebooks (each `IQ` format has its own custom codebook, NOT generic $\Lambda_{24}$), selective tensor recipes. | Stock-GGUF-safe zero-FLOP gauge preprocessing (keeping `lm_head` tied!), post-gauge candidate RD pricing, and paired-vs-KFAC / gate-Jacobian sensitivity audits. |
| **GPTQ / OBQ** (Frantar et al. 2023) & **GPTAQ / Qronos** (2025) | 1D inverse-Hessian causal compensation (`GPTQ`) and asymmetric accumulated-drift correction (`GPTAQ`/`Qronos`). | **Theorem L1** proves exact completed-square fusion of asymmetric teacher targeting + prior-anchored damping + 2D Kronecker-GPTQ Schur loss (`V-first → O-asym`). |
| **SmoothQuant / AWQ / OmniQuant / AffineQuant** (2023–2024) | Diagonal activation/weight scaling (`SmoothQuant`/`AWQ`), learned equivalent transforms (`OmniQuant`), invertible affine transforms (`AffineQuant`). | Closed-form symmetric SPD-ridge balanced metrics (`L2e`), exact multi-consumer RMSNorm fan-out (`Mechanism 2`), and SwiGLU neuron permutation (`Mechanism 3`). |
| **QuaRot / SpinQuant / FlatQuant / DuQuant / ButterflyQuant / OstQuant / DartQuant** (2024–2025) | Residual/attention orthogonal rotations (`QuaRot`), learned Stiefel rotations (`SpinQuant`), **learned structured non-orthogonal Kronecker affine maps (`FlatQuant` — prior PTQ is NOT restricted to $O(d)$!)**, outlier permutations (`DuQuant`), structured fast transforms (`ButterflyQuant`). | Analytic closed-form regularized bridge metrics (`A_\lambda`, geodesic $\kappa$-cap), stock-safe tied-head separation, and explicit interaction with GPTQ Schur pivots (`Q.8`). |
| **QuIP / QuIP# / QTIP / AQLM / VPTQ / NestQuant / HIGGS / HyperQuant** (2023–2026) | LDLQ/incoherence, $E_8$/nested lattices, trellis codes, additive/vector PTQ, Gaussianized codebooks, entropy coding. | Composable backends: vector/trellis codebooks operate on **causal innovations** after gauge preconditioning (note: ideal Gaussian Lloyd–Max over well-clipped uniform is only `0.008 bpw` at 2-bit / `0.057 bpw` at 3-bit). |
| **KronQ** (COLM 2026) | Kronecker-factored Fisher $H_X \otimes H_G$, BiIP, trace-product allocation. | Equation-by-equation comparison pending full KronQ audit; Gnomon adds constructive `Q.8` GMD gauges, `L1` asymmetric fusion, and candidate-level compensated Schur pricing (`Q.2b`). |
| **LoftQ / QERA / EoRA / SVDQuant / Nunchaku / SqueezeLLM / SpQR** | Quantized + low-rank/sparse residual repair, activation-aware error reconstruction, sensitivity-weighted non-uniform grids. | **Mechanism 1 (`mode_constrained_scale_refit`)** preserves rank-1–4 dangerous activation modes inside *existing* group scales at zero extra parameters/FLOPs; fallback is two-sided weighted residual SVD (`L_r = Γ^{-1/2}[Γ^{1/2} E H^{1/2}]_r H^{-1/2}`). |
| **MIT Attention Matching (`arXiv:2602.16284`), KIVI, KVQuant, SnapKV, DeepSeek MLA, GatedDeltaNet / Quamba** | Compacted KV mass/value matching, KV quant, latent KV, hybrid recurrent models. | Exact coupled hierarchical partial-pooling (`Mechanism 5b`), gauge-invariant single-deletion selection (`Mechanism 5a`), mass-contrast weighting, and sharp cubic DeltaNet bound (`Q.9`). *(Note: recorded `mit_am_rms_pg2` numbers describe our reproduction script until exact upstream equivalence is certified.)* |

---

## SECTION 2 — CORE THEOREMS (`Q.1`–`Q.9` & `L1`)

### Theorem Q.1 — Restricted-Quantizer Quotient Benefit & Shaping Reference `[T2/T3 + T4]`

Because an invertible gauge $g \in \mathcal{G}_{\mathrm{arch}}$ does not alter the unrestricted rate–distortion function when source and metric are transported consistently, its operational benefit is defined strictly with respect to a **hardware-restricted packed code family $\mathcal{C}_R$**:
$$D_{\mathcal{C}}(g, R) := \min_{\widehat{W} \in \mathcal{C}_R} \mathcal{L}\bigl(g^{-1}\cdot \widehat{W}\bigr), \qquad \mathcal{G}_{\mathrm{quot}}(R) := \frac{\min_{\widehat{W}\in\mathcal{C}_R}\mathcal{L}(\widehat{W})}{\min_{g\in\mathcal{G}_{\mathrm{arch}}}\min_{\widehat{W}\in\mathcal{C}_R}\mathcal{L}(g^{-1}\cdot \widehat{W})}.$$
- **Asymptotic High-Rate Reference (`[T4]`):** Under high-rate Gaussian assumptions, pure cell-shaping normalized second moments satisfy $\frac{1}{2}\log_2(G_1/G_\infty) = \frac{1}{2}\log_2(\pi e/6) = 0.2546\text{ bpw}$ ($E_8$: `0.1086`, $\Lambda_{24}$: `0.1707`). Real vector quantizers (`QTIP`, `AQLM`, `VPTQ`, `IQ`) also gain from density matching, overload reduction, and cross-coordinate sharing, while finite-rate 2–3 bit spectra enter reverse water-filling $D(R) = \frac{1}{d}\sum_i \min(\lambda_i, \theta)$. We therefore use $\mathcal{G}_{\mathrm{quot}}(R)$ measured on packed checkpoints — never additive high-rate sums — as the ground-truth figure of merit.

---

### Theorem Q.2 — Exact 2D Causal Kronecker-GPTQ Identity `[T1: LEAN + T4]`

Let $H \succ 0$ ($n \times n$) and $\Gamma \succ 0$ ($m \times m$) have upper-triangular inverse Cholesky factors $U^\top U = H^{-1}$ and $V^\top V = \Gamma^{-1}$, with conditional Schur variances
$$S_j := U_{jj}^{-2} = \operatorname{Var}(x_j \mid x_{>j}) \le H_{jj}, \qquad \tilde{S}_i := V_{ii}^{-2} = \operatorname{Var}(g_i \mid g_{>i}) \le \Gamma_{ii}.$$
Initialize $W^{\mathrm{cur}} := W$. For $i = 1, \dots, m$:
1. Quantize row $i$ of $W^{\mathrm{cur}}$ using standard 1D column-GPTQ with $U$, yielding quantized row $Q_{i,:}$ and per-step scalar rounding errors $\delta_{i,j} = w^{\mathrm{cur,upd}}_{i,j} - Q_{i,j}$.
2. Propagate the exact row residual downward into all remaining rows $i' > i$:
   $$W^{\mathrm{cur}}_{i',:} \;\leftarrow\; W^{\mathrm{cur}}_{i',:} - \frac{V_{i, i'}}{V_{i, i}}\bigl(W^{\mathrm{cur}}_{i,:} - Q_{i,:}\bigr).$$

Then for **ANY** scalar, group, or lattice rounding rule producing $\delta_{i,j}$, the finalized matrix $Q$ obeys the **exact algebraic identity**:
$$W - Q = V^\top E U \quad \left(E_{ij} := \frac{\delta_{ij}}{V_{ii} U_{jj}}\right) \qquad \Longrightarrow \qquad \operatorname{Tr}\!\bigl(\Gamma\,(W - Q)\,H\,(W - Q)^\top\bigr) \;=\; \sum_{i=1}^m \sum_{j=1}^n \tilde{S}_i\,S_j\,\delta_{ij}^2.$$

**Proof:**
By induction on $i$, before quantizing row $i$ we have $W^{\mathrm{cur}}_{i,:} = W_{i,:} - \sum_{a < i} V_{a,i}(E_{a,:} U)$. Standard 1D column-GPTQ on row $i$ updates $w^{\mathrm{cur}}_{i,k} \leftarrow w^{\mathrm{cur}}_{i,k} - \sum_{b < k} (\delta_{i,b}/U_{bb}) U_{b,k}$, so $W^{\mathrm{cur}}_{i,:} - Q_{i,:} = r_{i,:} U$ with $r_{i,j} = \delta_{i,j}/U_{jj}$. Setting $E_{i,:} := r_{i,:}/V_{ii}$ gives $W^{\mathrm{cur}}_{i,:} - Q_{i,:} = V_{ii}(E_{i,:} U)$, hence
$$W_{i,:} - Q_{i,:} = \sum_{a \le i} V_{a,i}(E_{a,:} U) = (V^\top E U)_{i,:},$$
and the downward propagation term $(V_{i,i'}/V_{ii})(W^{\mathrm{cur}}_{i,:} - Q_{i,:}) = V_{i,i'}(E_{i,:} U)$ preserves the inductive invariant identically for every $i' > i$. Finally,
$$\operatorname{Tr}\!\bigl(\Gamma (V^\top E U) H (U^\top E^\top V)\bigr) = \operatorname{Tr}\!\bigl((V\Gamma V^\top)\,E\,(U H U^\top)\,E^\top\bigr) = \operatorname{Tr}(I_m E I_n E^\top) = \|E\|_F^2 = \sum_{i,j}\tilde{S}_i S_j \delta_{ij}^2. \qquad \square$$

**Exact CPU Verification (`[T4]`):** Across 15 random spiked/power-law $(\Gamma, H)$ pairs (`24×32`, 3-bit), the identity holds to **`1.26 × 10⁻¹⁴`** max relative error, cutting true Kronecker-Fisher loss by **`56.0%`** vs 1D-GPTQ (`0.4405×`) and **`84.4%`** vs RTN (`0.1559×`) with **zero extra inference memory or FLOPs** (100% standard GGUF/GPTQ storage).

---

### Theorem Q.2b — The Compensation-Shadow Allocation Inversion `[T1: LEAN (2×2 witness) + T4]`

Under compensated quantization (1D-GPTQ or 2D Kronecker-GPTQ), the marginal distortion reduction from adding 1 bit to block/matrix $m$ is governed by the **post-compensation Schur trace** $\sum_{i,j} \tilde{S}_i S_j \delta_{ij}^2$, NOT the uncompensated marginal variance $\sum_{i,j} \Gamma_{ii} H_{jj} \delta_{ij}^2$ (used by GGUF `imatrix`, RTN-Fisher pilots, and KronQ's $\operatorname{tr}(H_G)\operatorname{tr}(H_X)$).

Because $\prod_j S_j = \det(H)$ while $\sum_j H_{jj} = \operatorname{Tr}(H)$:
- A **strongly correlated / low-effective-rank layer** ($\operatorname{Tr}(H)$ large, $\det(H)^{1/n}$ tiny) has $\sum_j S_j \ll \operatorname{Tr}(H)$: GPTQ absorbs almost all its rounding noise into later columns for free!
- An **isotropic high-entropy layer** ($\operatorname{Tr}(H)$ identical, $\det(H)^{1/n} \approx \frac{1}{n}\operatorname{Tr}(H)$) has $S_j \approx H_{jj}$: GPTQ **cannot compensate it**, so it suffers the full raw quantization loss!

**Exact Counterexample Verified (`[T4]`):** Two identical-weight layers (`32×64`) with identical $\operatorname{Tr}(H_A) = \operatorname{Tr}(H_B) = 64.0$ ($H_A$ having 2 spikes of `31.38` + 62 modes of `0.02`; $H_B = I_{64}$):
- RTN-Fisher / `imatrix` scores `A = 4.682 > B = 4.620` → allocates `3 bits` to `A` and `2 bits` to `B` → actual GPTQ total loss = **`4.6586`**.
- **Schur-Complement Allocation** sees $\sum S_A = 2.95 \ll \sum S_B = 64.0$ → allocates `2 bits` to `A` and `3 bits` to `B` → actual GPTQ total loss = **`1.0354`** (**`4.50×` lower error, `-77.8%`, at identical `2.50 bpw`!**).

---

### Theorem Q.3 — The $\mathrm{GL}_d$ Balanced-Hadamard Optimal Quantization Gauge Theorem `[T1: LEAN + T4]`

Consider ANY bilinear operator bridge $Y = W_2\,\mathcal{A}(W_1 X)$ admitting an exact invertible $\mathrm{GL}_d(\mathbb{R})$ symmetry $(W_1, W_2) \mapsto (M W_1, W_2 M^{-1})$ (which holds **identically with zero runtime overhead** for:
1. Every attention $(W_{V,h}, \{W_{O,h,g}\}_{g=1}^G)$ head — **unobstructed by RoPE, QK-Norm, GQA, and FlashAttention**!
2. Every GatedDeltaNet / linear-attention recurrent head $(W_{V,h}, S_t, W_{O,h})$ — **Theorem Q.7**!
3. Every decoupled-NoPE or pre-RoPE $(W_Q, W_K)$ pair — and every $2\times 2$ RoPE pair under its exact centralizer $(\mathbb{C}^\times)^{d_k/2} = \prod_{m=1}^{d_k/2}(\mathbb{R}_{>0}\cdot\mathrm{SO}(2))$!).

Let $P \succ 0$ be the intermediate activation covariance ($\mathbb{E}[v v^\top]$) and $Q \succ 0$ be the downstream Fisher Gramian ($W_2^\top \Gamma W_2$), and let $\sigma_1 \ge \dots \ge \sigma_d > 0$ be the **$\mathrm{GL}_d$-invariant Hankel singular values** defined as the eigenvalues of $(P^{1/2} Q P^{1/2})^{1/2}$ (equivalently $\sigma_j = \sqrt{\lambda_j(PQ)}$). Under $M \in \mathrm{GL}_d(\mathbb{R})$, define $\widetilde{P} := M P M^\top$ and $\widetilde{Q} := M^{-\top} Q M^{-1}$.

Then for **every** $M \in \mathrm{GL}_d(\mathbb{R})$:
1. **Universal Global Lower Bound (BOTH per-channel KV/activation AND per-row $W_2$ weight risk!):**
   $$J_{\mathrm{chan}}(M) := \sum_{j=1}^d \widetilde{P}_{jj}\widetilde{Q}_{jj} \;\ge\; \frac{1}{d}\left(\sum_{j=1}^d \sigma_j\right)^2, \qquad J_{\mathrm{row}}(M) := \frac{1}{d}\operatorname{Tr}(\widetilde{P})\operatorname{Tr}(\widetilde{Q}) \;\ge\; \frac{1}{d}\left(\sum_{j=1}^d \sigma_j\right)^2.$$
2. **Simultaneous Exact Achievement (Zero Extra Inference FLOPs):**
   Let $P^{1/2} Q P^{1/2} = U \Sigma^2 U^\top$ ($\Sigma = \operatorname{diag}(\sigma_1,\dots,\sigma_d)$), define the **balanced realization** $M_{\mathrm{bal}} := \Sigma^{1/2} U^\top P^{-1/2}$, and let $H_d \in O(d)$ be any flat orthogonal matrix ($|H_{ij}| = d^{-1/2}$, e.g. Walsh–Hadamard). Then the **Balanced-Hadamard Gauge** $M^* := H_d M_{\mathrm{bal}} \in \mathrm{GL}_d(\mathbb{R})$ satisfies
   $$\widetilde{P}^* = \widetilde{Q}^* = H_d \Sigma H_d^\top \implies \widetilde{P}^*_{jj} = \widetilde{Q}^*_{jj} = \frac{1}{d}\sum_{i=1}^d \sigma_i \;\; \forall j, \qquad J_{\mathrm{chan}}(M^*) = J_{\mathrm{row}}(M^*) = \frac{1}{d}\left(\sum_{j=1}^d \sigma_j\right)^2.$$
3. **Strict Separation Over BOTH AWQ/SmoothQuant ($\mathrm{Diag}_+(d)$) AND QuaRot/SpinQuant/QuIP# ($O(d)$):**
   - Diagonal scaling $D \in \mathrm{Diag}_+(d)$ leaves every product $\widetilde{P}_{jj}\widetilde{Q}_{jj} = P_{jj}Q_{jj}$ **strictly invariant**.
   - Orthogonal Hadamard $H_d \in O(d)$ achieves $\frac{1}{d}\operatorname{Tr}(P)\operatorname{Tr}(Q)$, losing by the **Bures–Cauchy–Schwarz Deficit**:
     $$\frac{J_{\mathrm{row}}(H_d)}{J_{\mathrm{row}}(M^*)} = \frac{\operatorname{Tr}(P)\,\operatorname{Tr}(Q)}{\|P^{1/2} Q^{1/2}\|_*^2} \;\ge\; 1,$$
     which is **unboundedly large** whenever $P$ carries massive activation outliers in low-Fisher directions (e.g., sink/null channels) or when $P$ and $Q$ occupy misaligned subspaces!

**Proof:**
First, for $J_{\mathrm{row}}(M)$, set $A := \widetilde{P}^{1/2}$ and $B := \widetilde{Q}^{1/2}$. By Cauchy–Schwarz for the Frobenius inner product against the polar factor of $AB$,
$$\operatorname{Tr}(\widetilde{P})\operatorname{Tr}(\widetilde{Q}) = \|A\|_F^2 \|B\|_F^2 \ge \|A B\|_1^2 = \left(\operatorname{Tr}\!\bigl((B A^2 B)^{1/2}\bigr)\right)^2 = \left(\operatorname{Tr}\!\bigl((P^{1/2} Q P^{1/2})^{1/2}\bigr)\right)^2 = \left(\sum_{j=1}^d \sigma_j\right)^2,$$
because $B A^2 B = \widetilde{Q}^{1/2}\widetilde{P}\widetilde{Q}^{1/2}$ is similar to $\widetilde{P}\widetilde{Q} = M(PQ)M^{-1}$, whose eigenvalues are $\sigma_1^2, \dots, \sigma_d^2$.
Second, for $J_{\mathrm{chan}}(M)$, replace $M$ by $D M$ with $D = \operatorname{diag}((\widetilde{Q}_{jj}/\widetilde{P}_{jj})^{1/4}) \in \mathrm{Diag}_+(d)$. This leaves $\widetilde{P}_{jj}\widetilde{Q}_{jj}$ unchanged while setting $\widetilde{P}'_{jj} = \widetilde{Q}'_{jj} = \sqrt{\widetilde{P}_{jj}\widetilde{Q}_{jj}}$. Then Cauchy–Schwarz plus AM-GM gives
$$J_{\mathrm{chan}}(M) = \sum_{j=1}^d (\widetilde{P}'_{jj})^2 \ge \frac{1}{d}\left(\sum_{j=1}^d \widetilde{P}'_{jj}\right)^2 = \frac{1}{d}\operatorname{Tr}(\widetilde{P}')\operatorname{Tr}(\widetilde{Q}') \ge \frac{1}{d}\left(\sum_{j=1}^d \sigma_j\right)^2.$$
Finally, for $M_{\mathrm{bal}} = \Sigma^{1/2} U^\top P^{-1/2}$, direct substitution yields $M_{\mathrm{bal}} P M_{\mathrm{bal}}^\top = \Sigma$ and $M_{\mathrm{bal}}^{-\top} Q M_{\mathrm{bal}}^{-1} = \Sigma^{-1/2} U^\top P^{1/2} Q P^{1/2} U \Sigma^{-1/2} = \Sigma$. Conjugating by flat $H_d$ sets every diagonal entry of $H_d \Sigma H_d^\top$ to $\frac{1}{d}\operatorname{Tr}(\Sigma) = \frac{1}{d}\sum_j \sigma_j$, achieving exact equality in both bounds simultaneously. $\square$

### Theorem Q.3b — Balanced-Hankel Spectral Split, Post-Training MLA, & Low-Rank Crossover `[T1: LEAN (truncation MSE) + T4]`

Working in the pre-Hadamard balanced basis $M_{\mathrm{bal}}$ ($\widetilde{P} = \widetilde{Q} = \Sigma$):
1. **Exact Post-Training Latent KV / Value-Bridge Truncation:** Dropping modes $j > r$ reduces **both** $(W_V, W_O)$ parameters and runtime $V$-cache memory by $r/d$ with **exact downstream Fisher MSE**
   $$\mathcal{E}_{\mathrm{trunc}}(r) = \sum_{j=r+1}^d \sigma_j^2 \qquad (\text{verified to } 2.21\times 10^{-14} \text{ in } \texttt{[T4]}).$$
2. **Exact Low-Rank Residual vs Uniform-Bit Crossover:** Keeping the top-$r$ Hankel modes at high precision $b_{\mathrm{lr}}$ (costing $\Delta b = \frac{r(m+n)}{mn} b_{\mathrm{lr}}$ bpw) plus uniform quantization on the bulk beats spending $\Delta b$ uniform bits on the whole matrix whenever
   $$\frac{\sum_{j=r+1}^d \sigma_j^2}{\sum_{j=1}^d \sigma_j^2} \;<\; 2^{-2\cdot \frac{r(m+n)}{mn} b_{\mathrm{lr}}}.$$
3. **Full Composed `Gnomon GQQ` Ablation Ladder on Unseen Test Data (`[T4]`):**
   Composing **Theorem Q.3** ($\mathrm{GL}_d$ Balanced-Hadamard) + **Theorem Q.2** (2D Causal Kronecker-GPTQ) on a correlated attention V–O head with 2 low-Fisher outliers (ZERO extra inference FLOPs, identical packed storage!):

   | Quantizer (ZERO extra inference FLOPs) | `3-bit` `W_O` OOD Fisher MSE | `3-bit` Joint `W_O + KV` MSE | `2-bit` `W_O` OOD Fisher MSE | `2-bit` Joint `W_O + KV` MSE |
   |---|---:|---:|---:|---:|
   | `1. Raw RTN` (GGUF-like scalar) | `7.2234` | `8.5185` | `29.6052` | `44.7196` |
   | `2. Raw 1D-GPTQ` (Frantar et al.) | `0.3118` | — | `2.2319` | — |
   | `3. Orth-Hadamard 1D-GPTQ` (QuaRot $O(d)$) | `0.5738` | `2.4449` | `3.5199` | `30.7821` |
   | `4. Orth-Hadamard 2D-Kron-GPTQ` | `0.2608` | — | `4.0319` | — |
   | `5. GL_d Balanced-Hadamard + 1D-GPTQ` | `0.1320` | — | `0.9107` | — |
   | **`6. GNOMON GQQ (GL_d Bal-Had + 2D Kron-GPTQ)`** | **`0.0663`** (`+1.56` bits vs QuaRot) | **`0.2396`** (`10.2×` below QuaRot!) | **`0.5993`** (`+1.28` bits vs QuaRot) | **`2.4684`** (matches `3-bit` QuaRot!) |

   *Notice Row 3 (`Orth-Hadamard`): orthogonal Hadamard actually HURT `W_O` vs Raw 1D-GPTQ (`0.5738` vs `0.3118`) because it smeared the 2 low-Fisher outlier modes across all 64 channels! $\mathrm{GL}_d$ Balanced-Hadamard eliminates that smearing completely before rotating.*

---

### Theorem Q.4 — Corrected Wishart Prior-Anchored Shrinkage & Asymmetric Teacher-Targeting Fusion (`L1`) `[T1: LEAN (L1) + T2/T3 + T4]`

1. **Corrected Wishart Shrinkage Formula (v2 Correction):** For $x \sim \mathcal{N}(0, C)$ with $\operatorname{diag}(C) = I$ ($\operatorname{Tr}(C) = d$) and $\widehat{C} = \frac{1}{N}\sum_{t=1}^N x_t x_t^\top$, exact matrix variance is $\mathbb{E}\|\widehat{C} - C\|_F^2 = \frac{\operatorname{Tr}(C^2) + d^2}{N}$ (the v1 formula omitted the square on $d$!). Shrinking $\widehat{C}_\alpha = (\widehat{C} + \alpha I)/(1 + \alpha)$ minimizes Frobenius risk at
   $$\alpha_* = \frac{V}{B} = \frac{(\operatorname{Tr}(C^2) + d^2)/N_{\mathrm{eff}}}{\|C - I\|_F^2}$$
   (verified in `[T4]`: Monte Carlo `8.3728` vs corrected `8.3590` vs old buggy `0.6090`). Because zero-trace shifts $\Delta$ still alter covariance, OOD damping is finalized by document-block CV, not $\operatorname{Tr}(\Delta)$.
2. **Theorem L1 — Exact Asymmetric Prior-Anchored Kronecker Completion of Squares `[T1: LEAN + T4]`:**
   Let $X \in \mathbb{R}^{n\times N}$ be drifted student inputs, $Y = W_0 X_{\mathrm{orig}}$ teacher targets, $H_\lambda = \frac{1}{N} X X^\top + \lambda D$, and $W_* = W_0 + \frac{1}{N}(Y - W_0 X) X^\top H_\lambda^{-1}$. Then for EVERY $Q \in \mathbb{R}^{m\times n}$,
   $$\frac{1}{N}\|\Gamma^{1/2}(QX - Y)\|_F^2 + \lambda \|\Gamma^{1/2}(Q - W_0)D^{1/2}\|_F^2 = J(W_*) + \operatorname{Tr}\!\bigl(\Gamma(Q - W_*) H_\lambda (Q - W_*)^\top\bigr),$$
   which composes **identically** with Theorem Q.2's 2D Schur loss (`1.29e-16` in `[T4]`), enabling **`V-first → O-asymmetric`** error absorption at zero extra inference FLOPs!
3. **Note on `mit_am_rms_pg2` `4x`-vs-`16x` Inversion:** Interpolation instability at $t/n_{\mathrm{ref}} \to 1$ reproduces the inversion synthetically (`[T4]`); real-model attribution requires logging per-head $s_{\min}(M), \kappa(M), \mathrm{df}_\lambda$.

---

### Theorem Q.8 — Optimal Conditional-Innovation Gauge (`Balanced-GMD`) & Regularized SPD-Ridge Balancing `[T1: LEAN (L2) + T4]`

Theorem Q.3 minimizes **marginal** surrogate risk $J_{\mathrm{row}}(M) = \frac{1}{d}\operatorname{Tr}(\widetilde{P})\operatorname{Tr}(\widetilde{Q}) \ge \frac{1}{d}(\sum_j \sigma_j)^2$ (appropriate for RTN / KV cache). Under **compensated GPTQ (`Q.2`)**, downstream risk depends on **conditional Schur pivots** $\sum_j S_j(\widetilde{P})$:
1. **Universal Lower Bound (`L2a/L2b` `[T1: LEAN]`):** For EVERY $M \in \mathrm{GL}_d(\mathbb{R})$,
   $$J_{\mathrm{comp}}(M) := \frac{1}{d}\operatorname{Tr}(\widetilde{Q})\sum_{j=1}^d S_j(\widetilde{P}) \;\ge\; d\det(PQ)^{1/d} = d\left(\prod_{j=1}^d \sigma_j\right)^{2/d},$$
   strictly below Q.3's marginal floor by $(\mathrm{AM}(\sigma)/\mathrm{GM}(\sigma))^2$.
2. **Constructive Achievement (`Balanced-GMD` & Full `M_comp` `[T1: LEAN (2×2) + T4 (d=32)]`):** Choosing the free orthogonal factor $R = R_{\mathrm{GMD}} \in O(d)$ via Geometric-Mean Decomposition equalizes ALL Schur pivots $S_1 = \dots = S_d = \det(\widetilde{P})^{1/d}$ (`2.39e-14` in `[T4]`). **`Balanced-GMD`** keeps the exact same balanced metric and condition number as Balanced-Hadamard while cutting compensated risk by `1.32×` on our `d=32` test (`8.66×` for full $M_{\mathrm{comp}} = R_{\mathrm{GMD}} Q^{1/2}$).
3. **Symmetric SPD-Ridge Regularization & Exact GQA Cross-Head Gramian (`L2e` `[T1: LEAN]`):** Normalizing $P, Q$ and adding $\lambda \operatorname{Tr}(A + A^{-1} - 2I)$ gives exact closed-form $A_\lambda = P_\lambda^{-1/2}(P_\lambda^{1/2} Q_\lambda P_\lambda^{1/2})^{1/2} P_\lambda^{-1/2}$, geodesic condition capping $M_t = R A_\lambda^{t/2}$ ($\kappa(M_t) = \kappa(A_\lambda^{1/2})^t$), and exact cross-query-head GQA Gramian $Q_{\mathrm{KV}} = \mathbb{E}[g_v g_v^\top]$ directly from `v_proj`'s backward hook.

---

### Theorem Q.5 — GQA Pooled-Anchor Cancellation & Hierarchical Empirical-Bayes Per-Query-Head $\beta^{(g)}$ `[T1: LEAN (nullspace safety) + T4 + T5]`

In a $G:1$ GQA group ($G = 4$ on Qwen3-4B, $G = 8$ on Llama-3-70B / Qwen3-32B), $G$ query heads $q^{(1)}, \dots, q^{(G)}$ share one physical KV head $(K, V)$:

1. **Obstruction Q.5a (Why `rg_pa_nbac85_rms` Lost to `pa_am_rms` on Every Cell of Qwen3-4B `[T5]`):**
   Pooling $G$ specialized query heads into a single mean anchor $q_0 = \frac{1}{G}\sum_{g=1}^G \bar{q}^{(g)}$ (`e2e_kv_engine.py:648`) breaks `MMA.2c` in two compounding ways: (i) $q_0$ sits far from all $G$ real query clusters, violating local Taylor validity even at zero shift, and forcing pooled cross-covariance rank $\ge G$ (violating `MMA.2`'s 2-slot rank-1 limit); (ii) QK-Norm compresses raw block logit span $R_g$, causing the fixed threshold `R_g > 8.0` to misclassify **`99.44%`** of Qwen3-4B WikiText heads (`0.56%` tropical) and `79.8%` of QuALITY heads into the broken pooled-$q_0$ `MMA.2c` branch.
   - **Fix:** Replace raw `R_g > 8.0` with a **per-query-head, QK-Norm-invariant dimensionless tropicality index** $\tau_{\mathrm{trop}}(h) = \max_{g=1}^G \mathbb{E}_q\bigl[\tanh(R_g(\delta^{(g)})/4)\bigr]$ (or normalized entropy deficit $1 - \frac{1}{\log L}\min_g \mathbb{E}_q[H(\pi^{(g)}(q))]$), computed around each head's **own** anchor $q_0^{(g)}$.
2. **Theorem Q.5b (Hierarchical Empirical-Bayes Per-Query-Head $\beta^{(g)}$ — Breaking the Shared-$\beta$ Bottleneck Without Marchenko–Pastur Variance Explosion!):**
   - Storing $G$ scalar biases $\{\beta^{(g)}\}_{g=1}^G$ per compacted KV slot costs only $G/(d_k + d_v) = \mathbf{1.56\%}$ memory for $G = 4, d_k = d_v = 128$!
   - **Crucial subtlety caught by `[T4]`:** Solving each head's $B^{(g)}$ *independently* around $\mathbf{1}$ cuts sample size by $G\times$, triggering Marchenko–Pastur variance inflation when $n_g$ is small!
   - **Exact Hierarchical Empirical-Bayes Estimator:** First compute the pooled group estimate $\widehat{B}_{\mathrm{shared}}$ on all $G n_g$ queries, then solve each head's residual **anchored to $\widehat{B}_{\mathrm{shared}}$**:
     $$\widehat{B}^{(g)} := \widehat{B}_{\mathrm{shared}} + M^{(g)\top}\bigl(M^{(g)} M^{(g)\top} + \lambda_h I_{n_g}\bigr)^{-1}\bigl(\mathbf{1} - M^{(g)}\widehat{B}_{\mathrm{shared}}\bigr), \qquad \widehat{\beta}^{(g)} = \log \operatorname{clip}(\widehat{B}^{(g)}, b_{\min}, b_{\max}).$$
   - **Exact CPU Verification (`[T4]`):** At `1.56%` slot overhead, Hierarchical EB $\beta^{(g)}$ slashes OOD **log-partition error $\mathrm{MSE}(\log Z)$ by `70.41%`** (`0.2038 → 0.0603`, strictly beating both shared-$\beta$ `0.2038` and naive uncoupled-$\beta$ `0.1824`!), directly collapsing the $(r(q) - \widehat{r}(q))$ sink/recent mass-imbalance term of Theorem `MMA.11`!

---

### Theorem Q.6 — Non-Orthogonal Weight–KV Coupling Under Stacked Compression `[T2/T3 + T4]`

When weight quantization ($\Delta W_Q, \Delta W_K, \Delta W_V$) is stacked with $r$-fold KV compaction keeping $t \ll L$ slots with positive mass multipliers $B_j = e^{\beta_j} \gg 1$:
- Value error $\Delta W_V$ enters linearly and is partially damped by `PA-AM`'s value ridge (`0.70×` in `[T4]`).
- Key error $\Delta W_K$ perturbs logits by $\eta_i(q) = q^\top \Delta W_K x_i$ inside $\exp(\cdot)$, causing **both** discrete top-$k$ support flips whenever $\Delta R_K$ crosses the $t$-th needle margin **and** $B_j$-amplified partition drift on retained slots.
- **Exact CPU Verification (`[T4]`):** Under `8x` `PA-AM` compaction, 3-bit `k_proj` MSE is **amplified `2.01×`** (`0.00936 → 0.01878`) while 3-bit `v_proj` MSE drops to **`0.70×`** (`0.00288 → 0.00203`), shifting the `k_proj / v_proj` sensitivity ratio from **`3.25×` (uncompacted) to `9.26×` (compacted)**!
- **Joint Lagrangian Consequence:** Models deployed with compacted KV caches MUST receive higher bit priority on `k_proj` and `q_proj` (especially on tropical needle heads) than uncompacted models.

---

### Theorem Q.7 & Q.9 — Idealized GatedDeltaNet Symmetry & Sharp Cubic Horizon Sensitivity `[T1: LEAN (L3) + T4]`

For the idealized GatedDeltaNet recurrence $S_t = \alpha_t S_{t-1}(I - \beta_t k_t k_t^\top) + \beta_t v_t k_t^\top$, $y_t = W_O(S_t q_t)$ ($\|k_t\|_2 = 1$):
1. **Idealized $\mathrm{GL}_{d_v}\times O(d_k)$ Symmetry & Real-Architecture Caveat (`[T1: LEAN]`):** Transforming $(W_V, W_O, W_K, W_Q, S_t) \mapsto (M W_V, W_O M^{-1}, U W_K, U W_Q, M S_t U^\top)$ preserves the idealized recurrence identically. **Architecture caveat (Architecture Audit):** deployed hybrid checkpoints often include depthwise conv1d, SiLU, output RMSNorm, and coordinatewise gating before $W_O$, which obstruct zero-FLOP folding into $W_V/W_O$; exact checkpoint-level equivalence MUST be verified before claiming zero-FLOP DeltaNet folding!
2. **Theorem Q.9 — Sharp Cubic Horizon Sensitivity & Softplus Gate Attenuation (`L3` `[T1: LEAN + T4]`, Correcting v1 Quartic Analogy):**
   Because DeltaNet writes along the **same** direction it erases, for $0 \le \beta_t \le 1$, $\|k_t\|_2 = 1$, $\|v_t\|_2 \le V$, $\alpha_t = \rho \in (0, 1)$, every step obeys the exact Frobenius contraction
   $$\|S_t\|_F^2 \le \rho^2 \|S_{t-1}\|_F^2 + \beta_t \|v_t\|_2^2 \implies \|S_t\|_F \le V\sqrt{\frac{1-\rho^{2t}}{1-\rho^2}}, \qquad \left\|\frac{\partial S_T}{\partial \log\rho}\right\|_F^2 \le V^2 \min\!\left(\frac{1}{(1-\rho)^3},\; T^3\right),$$
   which is **sharp cubic $O(V^2\min(T,\tau)^3)$** (matching orthogonal-write lower bound verified in `[T4]`), NOT quartic! Moreover, under standard $\log\alpha_t = -a\operatorname{softplus}(u_t)$ parameterizations, $|\partial\log\alpha_t/\partial u_t| = a\sigma(u_t) \le -\log\alpha_t \approx \tau^{-1}$ (`L3d` `[T1: LEAN]`), further attenuating preactivation sensitivity down to $O(\tau)$. Gate protection must therefore price the **actual chain-rule gate Jacobian**, never a blind universal multiplier!

---

## SECTION 3 — THE TWO-TRACK `GNOMON GQQ v2` PIPELINE (STOCK-GGUF SAFE vs CUSTOM-RUNTIME)

To eliminate the **tied-embedding trap** (`+389M` params = `+1.55 bpw` BF16 if `lm_head` is silently untied on `Qwen3-4B`!), `gqq_engine.py` (v2) enforces two strict tracks:
- **Track 1 — `stock_gguf_safe` (ZERO untied `lm_head`, ZERO extra bytes/FLOPs, 100% drop-in HF / `llama.cpp` GGUF!):**
  1. **V–O `Balanced-GMD` (Q.8) / `Balanced-Hadamard` (Q.3)** with symmetric SPD-ridge $A_\lambda$, geodesic condition cap ($\kappa \le 8$), and exact `v_proj` backprop GQA Gramian $Q_v$.
  2. **SwiGLU Neuron Permutation $\Pi$ + $\Gamma$-Diagonal $D$** (Mechanism 3, isolating outlier channels into dedicated contiguous `g=128` groups).
  3. **RMSNorm Fan-Out Shared Diagonal** across `(q,k,v)` and `(gate,up)` (Mechanism 2, covering **`64.95%`** of Qwen3-4B linear weights!).
  4. **Zero-Cost Operator-Mode-Constrained Scale Refitting** (Mechanism 1: $s_i^* = s_i^0 + B_i^{-1} A_i^\top (A_i B_i^{-1} A_i^\top)^\dagger (y_i^\top - A_i s_i^0)$) to preserve rank-1–4 massive-activation subspaces (e.g., `L06.down_proj`) inside existing FP16 group scales (`1,212×` subspace error reduction in `[T4]` after FP16 rounding!).
  5. **Asymmetric Prior-Anchored 2D Kronecker-GPTQ (`L1`)** with `V-first → O-asymmetric` residual absorption and fast batched block-diagonal output $\Gamma$ (`b_\Gamma \in \{16, 32, 64\}`).
  6. **Post-Gauge Candidate-Level Schur Allocation** on Pareto-pruned actual packed RD curves (audited by paired vs K-FAC $\chi_{\mathrm{pair}} = D_{\mathrm{paired}}/D_{\mathrm{KFAC}}$).
- **Track 2 — `custom_runtime` (explicitly budgets untied head or inverse output transform):** Adds true flat **Paley Hadamards** $H_{20}\otimes H_{128}$ (`d=2560`) and $H_{76}\otimes H_{128}$ (`d=9728`), optional rank-1–4 weighted residual SVD peel $L_r = \Gamma^{-1/2}[\Gamma^{1/2} E H^{1/2}]_r H^{-1/2}$, and native per-query-head $\beta^{(g)}$ KV kernels.

---

## SECTION 4 — ARCHITECTURAL HYPOTHESES (`A1`–`A4`, POST-ASTRA REVISION)

These four hypotheses require matched-FLOP pretraining validation (not yet proven laws):
1. **A1 — Gauge-Covariant QK-Norm / Pair-Isotropic RoPE:** Pair-isotropic norm weights preserve pairwise $SO(2)$; full $\mathrm{GL}_d$ requires structured covariant normalization $N_G(x) = x / \sqrt{x^\top G x + \epsilon}$ or decoupled NoPE subspaces.
2. **A2 — Native Per-Query-Head $\beta^{(g)}$ KV Ports (Coupled + Operator-Weighted):** Exact coupled partial pooling (`Mechanism 5b`) + gauge-invariant single-deletion selection $D_j^{\mathrm{delete}} = \mathbb{E}_q[(\frac{p_j}{1-p_j})^2\|v_j-y\|_Q^2]$ (`Mechanism 5a`) + mass-contrast weighting $w_{\mathrm{mass}}(q) = r^2(1-r)^2\|u-v\|_Q^2$ + `value_freeze` control (note: overhead is `1.56%` at equal precision, `6.25%` with FP16 $\beta$ on 4-bit KV).
3. **A3 — Shared Scalar-Block SwiGLU (Replacing Sign-Blind Radial Gating!):** Technical review showed radial gating $\operatorname{SiLU}(\|u_b\|/\sqrt{k})$ is sign-blind ($g(u)=g(-u)$). Replacing it with **Shared Scalar-Block SwiGLU** $h_b = \operatorname{SiLU}(w_{g,b}^\top x)\,V_b x$ (`[T1: LEAN]`) preserves signed directional gating AND full $\mathrm{GL}_k(\mathbb{R})$ symmetry on $(V_b, O_b)$ with fewer gate parameters!
4. **A4 — Gate-Jacobian-Safe Recurrent Parameterizations:** Design hybrid decay gates to bound the full chain-rule sensitivity $\frac{\partial S_T}{\partial w_\alpha} = \sum_t \frac{\partial S_T}{\partial\log\alpha_t}\frac{\partial\log\alpha_t}{\partial u_t}\frac{\partial u_t}{\partial w_\alpha}$ (`Theorem Q.9`), not merely nominal half-life.
