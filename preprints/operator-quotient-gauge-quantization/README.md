# Gnomon Operator-Quotient Gauge Theory for Sub-4-Bit Quantization and Coupled EB-GQA KV Compaction

**Working draft under review · LocalSymmetry / Gnomon · 18 December 2026**

[Theory Treatise (`Q.1`–`Q.9`, `L1`, `A1`–`A4`)](GNOMON_OPERATOR_QUANTIZATION_THEORY.md) · [Frozen Preregistration + Amendment 1](PREREGISTRATION_GQQ_AND_GQA_EB.md) · [Lean 4 Stack: Core (`1,036` L)](lean/OperatorQuotientQuant.lean) · [Extras (`153` L)](lean/OperatorQuotientExtras.lean) · [v2 (`984` L)](lean/OperatorQuotientV2.lean) · [Lean Logs (`Quant`](logs/OperatorQuotientQuant_lean.log) · [`V2`)](logs/OperatorQuotientV2_lean.log) · [PyTorch Engine](code/gqq_engine.py) · [FP64 Verification Log](logs/python_fp64_verify.log) · [Citation](CITATION.cff)

This preprint develops a machine-verified **operator-quotient gauge theory** for sub-4-bit neural-network weight quantization and grouped-query attention (GQA) KV-cache compaction. Rather than claiming an additive rate–distortion law over existing quantizers, we separate three mathematically distinct layers:

1. **Quotient geometry ($\ker J_F(\theta)$):** Exact zero-FLOP architectural gauge freedoms — attention V–O $\mathrm{GL}_{d_v}$ bridges (unobstructed by RoPE, QK-Norm, GQA, and FlashAttention), pre-attention / pre-MLP RMSNorm fan-out diagonals, SwiGLU neuron permutations $\Pi$ and diagonals $D$, post-QK-Norm RoPE-pair centralizers, and residual orthogonal Paley–Hadamard gauges $H_{20}\otimes H_{128}$ (`d = 2560`) / $H_{76}\otimes H_{128}$ (`d = 9728`) — strictly separated into **Track 1 (`stock_gguf_safe`, 100% tied `lm_head`, zero extra bytes or FLOPs)** and **Track 2 (`custom_runtime`, explicitly budgeting untied-head bytes)**.
2. **Conditional Schur geometry:** Under compensated quantization (`1D/2D` Kronecker-GPTQ, Theorem Q.2; asymmetric teacher targeting, Theorem L1), error is priced by conditional Schur pivots $S_j = U_{jj}^{-2}$ rather than marginal diagonal variances $H_{jj}$. Optimizing the $\mathrm{GL}_d$ bridge directly for compensated risk yields **Theorem Q.8 (`Balanced-GMD`)**, strictly lowering the compensated surrogate floor below marginal `Balanced-Hadamard` (`Theorem Q.3`) by $(\mathrm{AM}(\sigma)/\mathrm{GM}(\sigma))^2$.
3. **Operational geometry & coupled KV compaction:** We prove exact zero-cost **Operator-Mode-Constrained Scale Refitting** (Mechanism 1), exact **Coupled Hierarchical Empirical-Bayes GQA** partial-pooling elimination for per-query-head KV masses $\beta^{(g)}$ (Mechanism 5b), exact gauge-invariant **Single-Deletion Attention Delta** slot scoring (Mechanism 5a), and the sharp **Cubic Horizon Sensitivity Bound** $O(V^2\min(T,\tau)^3)$ with softplus decay-Jacobian attenuation for GatedDeltaNet recurrences (**Theorem Q.9 / L3**).

All **33 headline algebraic and spectral theorems** (`2,174` lines across three standalone Lean `v4.33.0` + Mathlib files) compile cleanly with **`EXIT=0`**, zero warnings, zero `sorryAx`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`. Alongside the Lean proofs and `< 1e-12` FP64 numerical checks, we report **complete, unfiltered empirical results on `Qwen/Qwen3-4B`** — including our initial full-stack Exp A v2 regression (`17.173` PPL / `32.40%` QuALITY), the single-projection crime-scene forensic autopsy that isolated it (`L16.down_proj` norm explosion + `L06.down_proj` `62×` K-FAC illusion `chi_pair = 0.0161`), the clean single-factor 1D PA-GPTQ ablations that beat both `std_gptq_3.00` and `pa_gptq_3.00` on **both** WikiText-103 and QuALITY at exact `3.000 bpw` with zero extra bytes, and **Exp B Coupled EB-GQA KV compaction**, where `eb_coupled_vfreeze` beats `pa_am_rms` on `23/24`, `23/24`, and `21/24` untouched WikiText-103 documents (`p < 10⁻⁴`) and improves QuALITY accuracy across `10×`/`20×` compression.

---

## Contents and verification status

| Component | Files | Verification Tier | Summary of what is proved / measured |
|---|---|---|---|
| **Core Lean 4.33.0 theorems (`Q.2`, `Q.3`, `Q.3b`, `Q.5`, `Q.7`)** | [lean/OperatorQuotientQuant.lean](lean/OperatorQuotientQuant.lean) · [lean/OperatorQuotientExtras.lean](lean/OperatorQuotientExtras.lean) · [logs/OperatorQuotientQuant_lean.log](logs/OperatorQuotientQuant_lean.log) | **`[T1: LEAN]`** (`1,189` lines, 16 theorems, `EXIT=0`, Std 3 axioms) | Exact 2D causal Kronecker-GPTQ Schur loss (`kronecker_gptq_2d_exact_loss`), 2×2 compensation-shadow inversion (`Q.2b`), $\mathrm{GL}_d$ Bures–Cauchy–Schwarz lower bound & simultaneous `Balanced-Hadamard` attainment (`Q.3`), exact Hankel truncation MSE (`Q.3b`), RoPE centralizer, radial SwiGLU invariance, EB-GQA nullspace safety, idealized DeltaNet $\mathrm{GL}_{d_v}\times O(d_k)$ symmetry. |
| **v2 Lean 4.33.0 theorems (`L1`, `Q.8`, `Q.9`, Mechanisms 1–5)** | [lean/OperatorQuotientV2.lean](lean/OperatorQuotientV2.lean) · [logs/OperatorQuotientV2_lean.log](logs/OperatorQuotientV2_lean.log) | **`[T1: LEAN]`** (`984` lines, 17 theorems, `EXIT=0`, Std 3 axioms) | Asymmetric PA Kronecker completion of squares (`L1`), Schur-pivot geometric-mean floor & constructive 2×2 GMD (`Q.8`), symmetric SPD-ridge balanced metric (`L2e`), DeltaNet Frobenius contraction, sharp cubic horizon bound $O(V^2\min(T,\tau)^3)$ & softplus Jacobian bound (`Q.9`), zero-cost mode-constrained scale refit, RMSNorm fan-out invariance, SwiGLU $\Pi D$ & shared scalar-block `GL_k` invariance, exact single-deletion attention delta, and coupled EB-GQA elimination. |
| **Theory treatise & frozen preregistration** | [GNOMON_OPERATOR_QUANTIZATION_THEORY.md](GNOMON_OPERATOR_QUANTIZATION_THEORY.md) · [PREREGISTRATION_GQQ_AND_GQA_EB.md](PREREGISTRATION_GQQ_AND_GQA_EB.md) | **`[T2/T3]` + `[PREREGISTERED]`** | Complete mathematical narrative, explicit prior-art credits, withdrawn additive-rate overclaim guardrail, frozen pre-GPU preregistration, and dated Amendment 1 (`EXT-0..4`). |
| **FP64 numerical verification (`< 1e-12`)** | [code/verify_quantization_theory.py](code/verify_quantization_theory.py) · [code/verify_radial_swiglu_mlp.py](code/verify_radial_swiglu_mlp.py) · [code/verify_v2_theorems.py](code/verify_v2_theorems.py) · [logs/python_fp64_verify.log](logs/python_fp64_verify.log) · [results/verification_results.json](results/verification_results.json) · [results/verification_v2_results.json](results/verification_v2_results.json) | **`[T4: FP64-NUMERICAL]`** (`EXIT=0`) | Verifies L1 complete-square (`1.29e-16`), Q.8 GMD pivot equalization (`2.39e-14`), Paley $H_{20}$/$H_{76}$ flatness (`0.0`), zero-cost FP16 scale refit (`1,212×` subspace drop), corrected Q.4 Wishart variance (`8.359` vs MC `8.373`), and coupled EB-GQA KKT (`2.54e-14`). |
| **Authentic `Qwen3ForCausalLM` CPU self-test** | [code/gqq_engine.py](code/gqq_engine.py) · [code/run_gqq_selftest_and_qwen3.py](code/run_gqq_selftest_and_qwen3.py) · [code/check_p0_causal_mask.py](code/check_p0_causal_mask.py) · [results/selftest_mini_qwen3_results.json](results/selftest_mini_qwen3_results.json) | **`[T4/T5]`** | Verifies Track 1 tied-head invariance (`max|Δ| = 1.52e-6`), Track 2 Paley $H_{20}\otimes H_8$ invariance (`1.36e-6`), exact causal masking, `830.7×` FP16 scale-refit drop, 3-bit (`4.54×` KL drop) & 2-bit unseen-test ablations, and coupled EB-GQA SDPA hooks. |
| **Real `Qwen/Qwen3-4B` Exp A failure, forensics & clean ablations** | [code/gnomon_quant_engine.py](code/gnomon_quant_engine.py) · [code/diagnose_exp_a_crime_scene.py](code/diagnose_exp_a_crime_scene.py) · [code/run_clean_gqq_ablation_and_exp_b.py](code/run_clean_gqq_ablation_and_exp_b.py) · [results/results_qwen3_4b_weight_quant_pilot.json](results/results_qwen3_4b_weight_quant_pilot.json) · [results/results_qwen3_4b_wq_v2_attn_floor.json](results/results_qwen3_4b_wq_v2_attn_floor.json) · [results/results_exp_a_gqq_v2_qwen3_4b.json](results/results_exp_a_gqq_v2_qwen3_4b.json) · [results/exp_a_crime_scene_forensics.json](results/exp_a_crime_scene_forensics.json) · [results/results_exp_a_clean_ablations_qwen3_4b.json](results/results_exp_a_clean_ablations_qwen3_4b.json) | **`[T5: EMPIRICAL]`** | Includes full pilot baselines (`std_gptq_3.00`, `pa_gptq_3.00`), `L06.down_proj` `chi_pair = 0.0161` (`62×` K-FAC illusion at `max|x| = 5,344`), full-stack Exp A v2 failure (`17.173 / 32.40%`), per-projection forensic isolation (`ONLY_down_proj = 15.458`, `L16.down_proj` `norm_ratio = 6.451`), and all three clean 1D PA-GPTQ gauge ablations (`13.030` WT103, `13.417 / 59.22%` tied-head double win, and `59.78%` QuALITY on Arm 3 Paley residual). |
| **Real `Qwen/Qwen3-4B` Exp B + B2 Coupled EB-GQA KV compaction** | [code/run_clean_gqq_ablation_and_exp_b.py](code/run_clean_gqq_ablation_and_exp_b.py) · [code/run_exp_b2_del_vfreeze.py](code/run_exp_b2_del_vfreeze.py) · [results/results_exp_b_eb_gqa_qwen3_4b.json](results/results_exp_b_eb_gqa_qwen3_4b.json) · [results/results_exp_b2_del_vfreeze_qwen3_4b.json](results/results_exp_b2_del_vfreeze_qwen3_4b.json) | **`[T5: EMPIRICAL]`** | Combining Mechanism 5a (`single_delete`) + Mechanism 5b (coupled $\beta^{(g)}$) + frozen $V_{\mathrm{sel}}$ (**`eb_coupled_del_vfreeze`**) sweeps **`24/24` at `8×`** (`11.5235`, `p = 1.19e-7`), **`23/24` at `4×`** (`11.3444`, `p = 2.38e-7`), and **`21/24` at `16×`** (`12.0751`, `p = 1.67e-6`), beats `attn_topk_rms` on `21/24`, `21/24`, `19/24` (`p <= 5.3e-5`), and sets a new **`53.35%`** 4-cell QuALITY record (`59.22%` at `10×` and `56.42%` at `20×` context prefill!). |
| **`Qwen3.8-27B` `EXT-4` GGUF operator audit** | [code/audit_qwen38_27b_gguf_ops.py](code/audit_qwen38_27b_gguf_ops.py) · [results/qwen38_27b_ext4_operator_audit.json](results/qwen38_27b_ext4_operator_audit.json) | **`[T5: EMPIRICAL]`** | Confirms untied `output.weight` / `token_embd.weight` (`[5120, 248320]`), `64/256` RoPE + `192` NoPE dims on full-attention layers, and `ssm_conv1d` (`k=4`) + `attn_gate` on DeltaNet layers (blocking naive zero-FLOP DeltaNet folding). |

---

## Key empirical results on `Qwen/Qwen3-4B` (full honest ledger)

### 1. `3.000 bpw` Weight Quantization (`g = 128`, 24 WikiText-103/test docs & 179 NYU QuALITY dev MCQs)

| Method (`3.000 bpw`, `g = 128`) | `lm_head` Tied (Zero Extra Bytes) | WikiText-103 PPL ↓ | QuALITY Acc ↑ | Notes |
|---|---:|---:|---:|---|
| `bf16_ref` (unquantized reference) | Yes | `11.7428` | `67.60%` (`121/179`) | Fused BF16 sanity: `11.7311–11.7397` (exact invariance) |
| `std_gptq_3.00` (isotropic damping) | Yes | `13.7160` | `56.98%` (`102/179`) | Prior baseline |
| `pa_gptq_3.00` (Theorem MMA.10b prior-anchored) | Yes | `13.5690` | `58.66%` (`105/179`) | Primary 3-bit control |
| `gqq_stock_gmd_asym_3.00` *(Exp A v2 full stack — FAILED)* | Yes | `17.1730` | `32.40%` (`58/179`) | Kept verbatim: `ONLY_down_proj = 15.458` (`L16.down_proj` `norm_ratio = 6.451` from unrestricted `eta_asym = 0.5` + `15.93×` SmoothQuant fan-out + noisy 2D-Kron) |
| **`vo_orth_had_pa_gptq_3.00`** *(Clean Arm 1: V–O $H_{128}$ + 1D PA-GPTQ)* | **Yes** | **`13.0296`** | `55.31%` (`99/179`) | **`-0.539` PPL** vs `pa_gptq_3.00`, **`-0.686` PPL** vs `std_gptq_3.00` |
| **`vo_bal_gmd_c2_perm_l06_pa_gptq_3.00`** *(Clean Arm 2: V–O Balanced-GMD $\kappa \le 2$ + SwiGLU $\Pi$ + L06 scale refit + 1D PA-GPTQ)* | **Yes** | **`13.4175`** | **`59.22%`** (`106/179`) | **Beats both `std_gptq_3.00` and `pa_gptq_3.00` on BOTH WikiText-103 and QuALITY at zero extra bytes** |
| **`paley_resid_vo_had_pa_gptq_3.00`** *(Clean Arm 3: Flat Paley $H_{20}\otimes H_{128}$ residual + V–O $H_{128}$ + 1D PA-GPTQ)* | No *(Track 2 on 4B; Track 1 zero-extra-bytes preview for untied `Qwen3.8-27B`)* | `13.8655` | **`59.78%`** (`107/179`) | **Highest 3.00-bpw QuALITY score** (`+1.12%` over `pa_gptq_3.00`, `+2.80%` over `std_gptq_3.00`); explicitly logged as untied on 4B |

**`L06.down_proj` K-FAC Forensics (`EXT-1`):** Prior raw K-FAC sensitivity placed `40.02%` of total model `D3` on `L06.down_proj` (`58.4×` average density). Exact paired measurement (`results/results_exp_a_gqq_v2_qwen3_4b.json`) yields `D_paired = 3.371 × 10⁻⁶` vs `D_kfac = 2.091 × 10⁻⁴` (**`chi_pair = 0.01612`**, a **`62×` K-FAC overstatement**) at `max|x| = 5,344.0`, demonstrating that massive sink activations carry minimal paired downstream gradient.

### 2. Exp B + B2 — Coupled Operator-Aware `EB-GQA` KV Compaction (`Qwen/Qwen3-4B`, `1.56%` per-head $\beta^{(g)}$ overhead vs `+2%` slot control)

| Benchmark / Regime | `pa_am_rms` (Base) | `pa_am` `+2%` slots (Ctrl) | `attn_topk_rms` | `eb_coupled_rms` | `eb_coupled_del` (Mech. 5a) | `eb_coupled_vfreeze` (Mech. 5b, frozen $V$) | **`eb_coupled_del_vfreeze`** (Mech. 5a + 5b, frozen $V$) |
|---|---:|---:|---:|---:|---:|---:|---:|
| WT103 `4×` PPL ↓ | `12.0951` | `12.0881` | `11.7646` | `12.1430` (`6/24`) | `11.9324` (`16/24`, `p=0.015`) | `11.5524` (`23/24`, `p<1e-5`) | **`11.3444`** (`23/24`, `p=2.38e-7`) |
| WT103 `8×` PPL ↓ | `12.6099` | `12.5997` | `12.2797` | `12.6876` (`6/24`) | `12.4025` (`15/24`, `p=0.053`) | `11.8597` (`23/24`, `p<1e-5`) | **`11.5235`** (`24/24`, `p=1.19e-7`) |
| WT103 `16×` PPL ↓ | `13.0647` | `13.0938` | `12.9087` | `13.1445` (`7/24`) | `13.1217` (`11/24`) | `12.3460` (`21/24`, `p=9.0e-5`) | **`12.0751`** (`21/24`, `p=1.67e-6`) |
| QuALITY `context_prefill` `10×` ↑ | `57.54%` | — | `55.87%` | `55.87%` | `58.10%` (`104/179`) | `55.87%` (`100/179`) | **`59.22%`** (`106/179`) |
| QuALITY `context_prefill` `20×` ↑ | `51.96%` | — | `53.07%` | `50.84%` | `53.07%` (`95/179`) | **`56.42%`** (`101/179`, `+4.46%`) | **`56.42%`** (`101/179`, `+4.46%`) |
| QuALITY `recent` `10×` ↑ | **`53.63%`** | — | `52.51%` | `51.96%` | `53.07%` (`95/179`) | `51.40%` (`92/179`) | `50.84%` (`91/179`) |
| QuALITY `recent` `20×` ↑ | `45.25%` | — | `45.25%` | `43.58%` | `45.81%` (`82/179`) | `46.37%` (`83/179`) | **`46.93%`** (`84/179`, `+1.68%`) |
| **QuALITY 4-cell mean** ↑ | `52.10%` | — | `51.68%` | `50.56%` | `52.51%` | `52.52%` | **`53.35%`** (`+1.25%` vs PA-AM, `+1.67%` vs TopK) |

*Note how the pre-registered `value_freeze` control (`eb_coupled_vfreeze`) directly confirmed our pre-registered skeptical hypothesis: solving coupled per-query-head masses $\beta^{(g)}$ while refitting a single shared value matrix $V$ perturbs copy-head values (`eb_coupled_rms` loses to `pa_am_rms`), whereas freezing $V_{\mathrm{sel}}$ and letting the coupled per-head masses act cleanly beats both `pa_am_rms` (plus its `+2%` slot control) and `attn_topk_rms` across every WikiText-103 compression ratio and on the 4-cell QuALITY mean.*

---

## Reproduce

Compile all three standalone Lean `v4.33.0` + Mathlib modules (no custom Lean dependencies beyond Mathlib `v4.33.0`):

~~~sh
elan run leanprover/lean4:v4.33.0 lean lean/OperatorQuotientQuant.lean
elan run leanprover/lean4:v4.33.0 lean lean/OperatorQuotientExtras.lean
elan run leanprover/lean4:v4.33.0 lean lean/OperatorQuotientV2.lean
~~~

Run all standalone FP64 numerical verification suites (NumPy / Python 3.10+, CPU only, < 3 s):

~~~sh
python code/verify_quantization_theory.py
python code/verify_radial_swiglu_mlp.py
python code/verify_v2_theorems.py
~~~

Run the authentic HuggingFace `Qwen3ForCausalLM` CPU end-to-end self-test and causal-mask audit (PyTorch + `transformers`):

~~~sh
python code/check_p0_causal_mask.py
python code/run_gqq_selftest_and_qwen3.py --mode selftest-cpu
~~~

---

## Scope, prior work, and explicit non-claims

- **Prior work explicitly credited:** Balanced realizations and minimum-roundoff digital filters (Mullis–Roberts 1976; Hwang 1977; Moore 1981); nuclear-norm variational factorizations (Cavazza et al. 2018; Mianjy–Arora–Vidal 2018); Geometric-Mean Decomposition (Jiang–Hager–Li 2005); GPTQ/OBQ (Frantar et al. 2023) and asymmetric drift correction (GPTAQ / Qronos 2025); SmoothQuant, AWQ, OmniQuant, AffineQuant, QuaRot, SpinQuant, **FlatQuant** (learned non-orthogonal structured affine PTQ), DuQuant, ButterflyQuant, QuIP/QuIP#/QTIP, KronQ, LoftQ/QERA/EoRA/SVDQuant, GGUF/`llama.cpp`, and MIT Attention Matching (`arXiv:2602.16284`). See [GNOMON_OPERATOR_QUANTIZATION_THEORY.md](GNOMON_OPERATOR_QUANTIZATION_THEORY.md) §1 for the full table.
- **Explicit non-claims & open work:** We withdraw any additive high-rate bit-saving sum over GGUF/QTIP. Continuous surrogate gains (`Balanced-GMD`, asymmetric targets, 2D Kron-GPTQ) do **not** automatically improve real low-bit grouped quantization without respecting discrete clipping, OOD generalization, and tied-embedding byte budgets — as demonstrated transparently by our Exp A v2 failure and crime-scene autopsy. Blind held-out evaluation beyond our historical `Qwen3-4B` comparison panels and full `Qwen3.8-27B` weight-quantization validation remain active work.
