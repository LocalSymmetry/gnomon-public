# Preregistration: Gnomon Gauge-Quotient Quantization (`GQQ`), Hierarchical EB GQA-$\beta^{(g)}$, & GatedDeltaNet Horizon Tests (`GNOMON-GQQ-2026-12-18`)

- **Date / Status:** 2026-12-18 PT — **FROZEN PRIOR TO ANY GPU EVALUATION OF `GQQ`, `2D-Kron-GPTQ`, `Schur Allocation`, OR `Hierarchical EB GQA` ON `Qwen3-4B` OR `Qwen3.8-27B`!**
- **Standard Compliance:** Written strictly under our six-element preregistration protocol (all 6 required elements: hypothesis, quantitative predictions, falsification conditions, named confounds, frozen sample & controls, and explicit default skeptical expectation).
- **Theory Reference:** [GNOMON_OPERATOR_QUANTIZATION_THEORY.md](GNOMON_OPERATOR_QUANTIZATION_THEORY.md) (`Theorems Q.1–Q.7`) · [code/verify_quantization_theory.py](code/verify_quantization_theory.py) (`[T4]` CPU-exact verification).
- **Zero-Conflict Rule:** Do NOT run until the active `run_qwen3_4b_master.py` GPU job completes cleanly. Use strictly quarantined evaluation splits (`WikiText-103/test`, NYU `QuALITY` dev, and long-context `RULER`/`Needle` synthetic or real benchmarks) with ZERO calibration overlap (`WikiText-103/validation` only).

---

## EXPERIMENT A — `GQQ` Weight + KV Quantization on `Qwen/Qwen3-4B` (`2.50` & `3.00 bpw`, Zero Extra Inference FLOPs)

### 1. Hypotheses
- **H_A1 (Theorem Q.3 — $\mathrm{GL}_{d_v}$ Balanced-Hadamard beats Raw & Orthogonal Hadamard on real Qwen3-4B attention V–O heads):** Fusing $M_h^* = H_{d_v} M_{\mathrm{bal}, h}$ into `(v_proj, o_proj)` across all 36 layers × 8 KV heads (`d_v = 128`) produces strictly lower `3-bit` and `2-bit` layerwise Fisher reconstruction error AND strictly lower end-to-end `WikiText-103/test` PPL than BOTH raw-basis `PA-GPTQ` and orthogonal Hadamard $H_{d_v} \in O(d_v)$ (`QuaRot`-style) at identical `g = 128` storage and zero extra inference FLOPs.
- **H_A2 (Theorem Q.2 — Exact 2D Causal Kronecker-GPTQ beats 1D PA-GPTQ):** Adding causal output-Fisher row compensation $V = \operatorname{chol}_{\mathrm{up}}(\Gamma^{-1})$ on top of 1D `PA-GPTQ` reduces end-to-end `WikiText-103/test` PPL at `2.50 bpw` and `3.00 bpw` without hurting OOD `QuALITY` MCQ accuracy.
- **H_A3 (Theorem Q.2b — Schur-Complement Bit Allocation beats RTN-Fisher Bit Allocation):** Replacing `D_m(b) = s_out^T (W - Q_RTN)^2 s_in` with post-compensation Schur distortion $\sum_{i,j} \tilde{S}_i S_j \delta_{ij}^2(b)$ shifts bits AWAY from highly correlated low-effective-rank projections and TOWARD isotropic full-rank projections, improving `2.50 bpw` PPL and `QuALITY` accuracy at the exact same average `bpw`.

### 2. Quantitative Predictions & Falsification Conditions
- **P_A1 (`GL_d` vs `O(d)` on Qwen3-4B V–O):** Across Qwen3-4B's 288 physical V–O head bridges, the median empirical Bures–Cauchy–Schwarz ratio $\operatorname{Tr}(P_h)\operatorname{Tr}(Q_h)/\|P_h^{1/2}Q_h^{1/2}\|_*^2$ exceeds **`1.8×`** (`>= 0.42` theoretical free bits), and fusing `GL_d` Balanced-Hadamard reduces 2-bit `o_proj` + 3-bit V-cache joint reconstruction error by **`>= 25%`** vs orthogonal Hadamard $H_{128}$.
  - *Falsification:* Falsified if median Bures ratio `< 1.25×` OR if `GL_d` Balanced-Hadamard produces equal/higher end-to-end PPL than orthogonal Hadamard $H_{128}$ at `2.50 bpw`.
- **P_A2 (End-to-End `2.50 bpw` Composed `GQQ` vs Pilot `gnomon_mixed_2.50` & `std_gptq_3.00`):** Full `GQQ` (`GL_d` V–O Balanced-Hadamard + SwiGLU $\Gamma$-diagonal + 2D Causal Kronecker-GPTQ + Schur allocation) at **`2.50 bpw`** reduces `WikiText-103/test` PPL by **`>= 0.25` PPL** vs `gnomon_mixed_2.50` (RTN-Fisher + 1D PA-GPTQ) AND narrows the gap to uniform `3.00 bpw` `std_gptq_3.00` by **`>= 40%`** (and retains **`>= 93%`** of `BF16` `QuALITY` accuracy at `2.50 bpw`).
  - *Falsification:* Falsified if `GQQ-2.50` improves `< 0.10` PPL over `gnomon_mixed_2.50` OR drops `QuALITY` accuracy by `> 1.5%` relative to `gnomon_mixed_2.50`.
- **P_A3 (Schur vs RTN-Fisher Rank Inversion):** Spearman rank correlation between RTN-Fisher per-param priority and Schur-complement per-param priority across Qwen3-4B's 252 matrices is `< 0.85` (meaning `>= 15%` of matrices swap bit-tiers), and Schur allocation beats RTN-Fisher at matched `2.50 bpw` on `WikiText-103/test`.
  - *Falsification:* Falsified if Spearman `>= 0.95` OR Schur allocation trails RTN-Fisher on both `WikiText-103/test` and `QuALITY`.

### 3. Named Confounds Measured Alongside
1. **Condition number of $M_{\mathrm{bal}, h}$:** Near-zero eigenvalues of $P_h$ can inflate $\|M_h\|_2 \|M_h^{-1}\|_2$ and amplify BF16/FP16 numerical rounding or OOD covariate shift; therefore regularize $P_h \leftarrow P_h + \varepsilon_{\mathrm{bal}} \frac{\operatorname{Tr}(P_h)}{d_v} I$ ($\varepsilon_{\mathrm{bal}} \in \{10^{-3}, 10^{-2}\}$, fixed prior to test!) and log $\kappa(M_h)$ per head.
2. **Calibration-to-test $\Gamma$ overfitting in 2D-Kron-GPTQ:** Downstream output Fisher $\Gamma_\ell$ estimated from only 16 `WikiText-103/val` chunks (`4,096` tokens) could be noisy on `d_out = 9,728` MLP projections; measure exact OOD `QuALITY` degradation alongside in-domain `WikiText-103/test` PPL, and enforce shrinkage $\Gamma_\ell \leftarrow \Gamma_\ell + \alpha^*_\Gamma \operatorname{diag}(\Gamma_\ell)$ (or block-diagonal per-head $\Gamma_h$ on attention!).
3. **Static group clipping (`g = 128`) interaction with downward row propagation:** Downward propagation in 2D-Kron-GPTQ shifts row $i'$ slightly outside its pre-computed `[w_min, w_max]` range; log clipping saturation fraction (`%` of entries hitting `0` or `maxq`) per layer.

### 4. Sample & Controls
- **Calibration:** Identical `WikiText-103/validation` (`16×256` Fisher, `32×512` Hessians).
- **Test Splits:** Identical `24` untouched `WikiText-103/test` docs + `20` untouched `QuALITY` dev articles (`179` MCQs).
- **Matched Controls (all exact `g = 128`, identical `bpw +/- 0.005`):** `bf16_ref`, `std_gptq_3.00`, `gnomon_mixed_2.50` (1D PA-GPTQ + RTN-Fisher), `orth_had_2.50` ($O(d_v)$ Hadamard control isolating $\mathrm{GL}_{d_v}$ from $O(d_v)$!), `gqq_gl_1d_2.50`, `gqq_full_2.50`.

### 5. Default Skeptical Expectation
*The default skeptical expectation is that on real `Qwen3-4B` (whose per-head QK-Norm and SwiGLU MLP already consume `~75%` of total weights where only diagonal scaling applies, leaving attention V–O as `~12%` of total parameters!), `GL_d` Balanced-Hadamard produces a large, clean win on attention V–O and V-cache quantization specifically, while whole-model `2.50 bpw` PPL gains depend heavily on whether 2D Kronecker-GPTQ and Schur allocation generalize cleanly on the large MLP matrices without overfitting $\Gamma_\ell$. If `GL_d` helps V–O + KV massively while whole-model 2D-Kron-GPTQ overfits on `9,728`-dim MLPs, we narrow the claim cleanly to block-structured / attention + KV `GQQ`.*

---

## EXPERIMENT B — Hierarchical EB Per-Query-Head $\beta^{(g)}$ & Dimensionless Tropical Router on `Qwen/Qwen3-4B` KV Compaction

### 1. Hypotheses
- **H_B1 (Theorem Q.5b):** Replacing shared $\beta \in \mathbb{R}^t$ with **Hierarchical Empirical-Bayes Per-Query-Head $\beta^{(g)} \in \mathbb{R}^{G \times t}$** (anchored around $\widehat{B}_{\mathrm{shared}}$, `1.56%` slot memory overhead) closes `>= 50%` of the `pa_am_rms` vs `attn_topk_rms` gap on `WikiText-103/test` (`4x/8x/16x`) AND strictly improves `QuALITY` accuracy over both `pa_am_rms` and `attn_topk_rms` at `10x` and `20x`!
- **H_B2 (Obstruction Q.5a):** Replacing the pooled-$q_0$ `R_g > 8.0` router with a per-query-head dimensionless entropy/$\tanh(R_g/4)$ router + per-head-gated `MMA.2c` (or pure `EB-PA-AM` on heterogeneous GQA heads where $\min_{g \ne g'} \cos(\bar{q}^{(g)}, \bar{q}^{(g')}) < 0.5$) eliminates the `rg_pa_nbac85_rms < pa_am_rms` regression across all 4 `QuALITY` cells!

### 2. Quantitative Predictions & Falsification Conditions
- **P_B1:** On `Qwen/Qwen3-4B` `WikiText-103/test` (`24` untouched docs, `4x / 8x / 16x`), `eb_gqa_pa_am_rms` beats `pa_am_rms` on **`>= 18/24` docs** (paired Wilcoxon `p < 0.01`) and matches or beats `attn_topk_rms` at `8x` and `16x`.
- **P_B2:** On `Qwen/Qwen3-4B` `QuALITY` (`179` MCQs, `10x` and `20x`, both `context_prefill` and `recent`), `eb_gqa_pa_am_rms` achieves strictly higher mean accuracy across the 4 cells than BOTH `pa_am_rms` (`49.60%` mean) and `attn_topk_rms` (`51.68%` mean), with **`+2.0%` or greater** gain on at least one `20x` cell.
- *Falsification:* Falsified if `eb_gqa_pa_am_rms` fails to beat `pa_am_rms` on `WikiText-103/test` OR scores strictly lower mean accuracy than `pa_am_rms` across the 4 `QuALITY` cells.

### 3. Named Confounds & Default Skeptical Expectation
- **Confound:** `1.56%` extra slot memory (4 floats per 256-float slot) — control by giving `attn_topk_rms` / `pa_am_rms` `+2%` extra slots (`+1` to `+4` slots) as a byte-exact budget control!
- **Default Skeptical Expectation:** *If `attn_topk_rms` beats `pa_am_rms` on short WikiText-103 mainly because `PA-AM`'s shared $V$ update perturbs copy-head values rather than because of shared $\beta$, then per-head $\beta^{(g)}$ will improve $\log Z$ / `QuALITY` (`10x`/`20x`) while still needing adaptive `lam_v` (Theorem Q.4) to beat `attn_topk_rms` on short WikiText.*

---

## EXPERIMENT C — GatedDeltaNet $\mathrm{GL}_{d_v} \times O(d_k)$ Gauge & Horizon-Corrected Decay Pricing on `Qwen3.8-27B`

### 1. Hypotheses & Predictions (Theorem Q.7)
- **H_C1 (Horizon-Corrected Decay Pricing vs GGUF `imatrix`):** On `Qwen3.8-27B` (hybrid GatedDeltaNet + periodic full attention), quantizing at `~2.5–3.0 bpw` with standard short-chunk (`T = 256`) calibration causes long-context (`T = 4096` / `8192`) perplexity and Needle/QuALITY accuracy to degrade disproportionately relative to short-context (`T = 512`) PPL. Upgrading long-half-life DeltaNet decay/write projections (`a_proj`, `b_proj` with empirical $\bar{\rho}_h > 0.99$) to `6–8` bits via **Theorem Q.7's analytic horizon multiplier** (costing `< 0.03 bpw` total!) recovers **`>= 50%`** of the long-context (`T >= 4096`) quantization degradation!
- **H_C2 ($\mathrm{GL}_{d_v} \times O(d_k)$ Balanced State-Space Gauge):** Fusing left $\mathrm{GL}_{d_v}$ Balanced-Hadamard $M_h^*$ + right $O(d_k)$ Hadamard $H_{d_k}$ into GatedDeltaNet layers reduces **4-bit recurrent state $S_t$ quantization error** by **`>= 40%`** vs raw-basis 4-bit state quantization at zero extra inference FLOPs!
- *Falsification:* Falsified if (a) upgrading DeltaNet decay/write projections recovers `< 10%` of `T >= 4096` degradation (meaning the degradation came from MLP/full-attention layers rather than decay-gate bias), OR (b) $\mathrm{GL}_{d_v} \times O(d_k)$ fails to reduce 4-bit state error by `>= 15%` vs raw-basis / $O(d_v)$-only controls.
- **Default Skeptical Expectation:** *Per 2025–2026 empirical hybrid-state studies, early DeltaNet layers can dominate error even when their decay half-life is moderate; therefore we log BOTH per-layer depth AND empirical $\bar{\rho}_h$ to separate early-layer amplification from long-horizon decay amplification cleanly.*


---

## DATED AMENDMENT 1 (`2026-12-18`, Post-Audit Pre-Execution Revision — Prior to Any GPU Execution!)

*The original frozen preregistration above is preserved verbatim. Before executing any GPU test on `Qwen/Qwen3-4B` or `Qwen3.8-27B`, we record the following transparent corrections and extension arms surfaced during our pre-execution technical audit:*

### 1. Arithmetic, Baseline & Statistical Corrections
1. **Corrected `pa_am_rms` 4-cell QuALITY baseline (`P_B2`):** The exact mean of the four `results_qwen3_4b_quality_record.json` cells for `pa_am_rms` is **`52.10%`** (NOT `49.60%` as written in `P_B2` above; `attn_topk_rms` = `51.68%`). `P_B2` must therefore beat **`52.10%`**.
2. **Sign-test vs Wilcoxon separation (`P_B1`):** `18/24` wins corresponds to exact one-sided sign-test $p = 0.01133$ (two-sided `0.02266`), not `p < 0.01`. Report doc win count AND exact Wilcoxon signed-rank $p$ independently; for QuALITY report article-clustered paired intervals alongside raw MCQ counts.
3. **Stretch target clarification (`P_A2`):** `93%` of BF16 QuALITY (`113/179 = 63.13%`, `+46` answers over `gnomon_mixed_2.50` and `+8` over our best 3-bit model) is explicitly tagged as a **stretch target**; the primary 3.00-bpw decision gate is beating `pa_gptq_3.00` (`13.569` PPL / `58.66%` QuALITY) at **exact matched total storage bytes (zero untied `lm_head` bloat!)**, and the primary 2.50-bpw gate is beating `naive_mixed_gptq_2.50` (`18.008`) while preserving `>= 67/179` QuALITY answers.
4. **Spearman vs tier swaps (`P_A3`):** Measure Spearman $\rho$ AND actual matrix bit-tier swap fraction independently.
5. **Untouched-panel disclosure:** Since `WikiText-103/test` (24 docs) and `QuALITY` dev (20 articles) have now been evaluated by prior pilot runs, treat them as **historical comparison panels** and reserve a fresh blind held-out split before any final publication claim.

### 2. New Extension Arms (Labeled `EXT-*`, Zero Silent Overwrites)
- **`EXT-0` (Tied-Head Stock-GGUF Track Separation):** Never silently untie `lm_head` (`+389M` params = `+1.55 bpw` BF16!). Primary GPU run uses **Track 1 (`stock_gguf_safe`, 100% tied `lm_head`)**: V–O `Balanced-GMD` (`Q.8`) + symmetric SPD-ridge + geodesic $\kappa \le 8$ + exact `v_proj` backprop GQA Gramian $Q_v$ + SwiGLU permutation $\Pi$ & diagonal $D$ + RMSNorm fan-out diagonal (`64.95%` of linear params). Any residual Paley Hadamard ($H_{20}\otimes H_{128}$) arm runs separately under **Track 2 (`custom_runtime`)** with full untied bytes reported.
- **`EXT-1` (`L06.down_proj` Forensics & Zero-Cost Scale Refit):** Measure exact paired vs K-FAC ratio $\chi_{\mathrm{pair}} = D_{\mathrm{paired}} / D_{\mathrm{KFAC}}$ on `L06.down_proj` (`40.02%` of raw `D3`, `58.4×` density vs `0.283×` for the other 35 `down_proj` matrices) before surgery; test zero-cost **Mechanism 1 (`mode_constrained_scale_refit`)** on top-4 `L06.down_proj` input modes.
- **`EXT-2` (Theorem L1 Asymmetric PA 2D Kron-GPTQ Ablation):** Isolate `V-first → O-asymmetric` ($\eta \in \{0, 0.5\}$) and block-diagonal output $\Gamma$ (`b_\Gamma = 32`) cleanly against `Balanced-Hadamard` (`Q.3`) and `Balanced-GMD` (`Q.8`).
- **`EXT-3` (Coupled Operator-Aware `EB-GQA` + `value_freeze` Control):** Replace two-stage `EB-GQA` with exact coupled partial pooling (`Mechanism 5b`) and run three explicit arms: `eb_coupled_rms`, `eb_coupled_vfreeze` (no value refit!), and `eb_coupled_del` (gauge-invariant single-deletion `Mechanism 5a`).
- **`EXT-4` (GatedDeltaNet Checkpoint Audit First):** Before claiming zero-FLOP $\mathrm{GL}_{d_v}$ folding or horizon pricing on `Qwen3.8-27B`, verify actual checkpoint operators (conv1d, SiLU, output RMSNorm, gate Jacobian under Theorem Q.9's sharp cubic bound).
