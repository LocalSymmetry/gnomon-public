# Gauge-Calibrated and Prior-Anchored Attention Compaction: Rank Barriers, Nullspace Collapse, and Zero-Cost Regime Routing in Transformer KV Caches

**Working draft under review · LocalSymmetry / Gnomon · 18 December 2026**

[LaTeX Manuscript (`main.tex`)](main.tex) · [Theory Backbone (`paper2_theory_backbone.tex`)](paper2_theory_backbone.tex) · [Frozen Preregistration](PREREGISTRATION_E2E_RECORD.md) · [Lean 4 Module (`MomentMatchedAttention.lean`)](lean/MomentMatchedAttention.lean) · [Lean Axiom Audit](logs/MomentMatchedAttention_lean.log) · [KV Compaction Engine](code/e2e_kv_engine.py) · [Figures (`fig1`–`fig4`)](figures/) · [Citation](CITATION.cff)

Compressing Transformer KV caches requires preserving both conditional attention output $F(q)$ and log-partition mass $\log Z(q)$ for unseen future queries. This preprint develops the geometric and algebraic theory of gauge-calibrated virtual KV compaction, machine-verifies its core algebraic invariants (`9` declarations in `Vor.Gnomon.MomentMatchedAttention` for Theorems `MMA.2` and `MMA.2b`, Lean `v4.33.0` + Mathlib, zero `sorryAx`, `[propext, Classical.choice, Quot.sound]`), and validates it under two frozen preregistrations across `GPT-2`, `Pythia-160M`, and `Qwen/Qwen3-4B` on untouched `WikiText-103/test` and official untruncated NYU `QuALITY v1.0.1` dev (`179` MCQs).

## Main theoretical and empirical contributions

1. **Rank Barrier & $\mathrm{GL}_r(\mathbb{R})$ Gauge Invariance (`MMA.2`, `MMA.2b` — `[T1: LEAN]`):** Exact virtual-slot compression matching first-order cross-covariance $C$ requires $b \ge 1 + \operatorname{rank}(C)$ slots, admits exact $\mathrm{GL}_r(\mathbb{R})$ simplex gauge invariance, and obeys closed-form laws $F_\alpha = \bar{v} + \alpha a \tanh(t/\alpha)$ and $\log Z_\alpha = \log Z_0 + \bar{k}^\top \delta + \log\cosh(t/\alpha)$.
2. **Fourth-Moment Curvature Gauge & Shift-Invariant Regime Bounds (`MMA.2c`, `MMA.4b`, `MMA.8–9`, `MMA.11`):** Derives the optimal fourth-moment curvature gauge $\rho_Z^*$ and shift-invariant logit-span bounds via $R_g(\delta)$ separating smooth and tropical attention heads.
3. **Reference-Query Rank-Deficiency Obstruction (`MMA.10`) & Prior-Anchored Dual-Ridge AM (`PA-AM`, `MMA.10b`):** Proves that unconstrained least-squares or zero-centered ridge in Attention Matching (`arXiv:2602.16284`) shrinks $\ker(X)$ and $\ker(M)$ toward zero, causing catastrophic RoPE collapse (`Pythia-160M`: `11,895–228.9M` PPL) and long-context `QuALITY` drops (`35.20%`). Anchoring to $(B_0 = \mathbf{1}, V_{\mathrm{sel}})$ eliminates nullspace collapse while running `2.5×–3.9×` faster:
   - **WikiText-103/test:** `PA-AM` wins **`9/9`** cells across `GPT-2`, `Pythia-160M`, and `Qwen/Qwen3-4B` vs MIT AM and Ridge-0 (`p <= 0.02`; `8/9` at `p <= 1.2e-4`).
   - **Untruncated NYU QuALITY (`179` MCQs, `Qwen/Qwen3-4B`):** `PA-AM` wins **`4/4`** cells vs MIT AM — **`+22.34%`** at `10×` context prefill (`57.54%` vs `35.20%`, `p = 4.71 × 10⁻⁶`) and **`+11.73%`** at `10×` online recent (`53.63%` vs `41.90%`, `p = 3.09 × 10⁻³`).
4. **Zero-Cost $R_g > 8$ Routing (`RG-PA-NBAC`) & Honest QK-Norm Regime Discovery:** Cuts `GPT-2` `16×` $\Delta\text{PPL}$ by `31.1%` vs `TopK-RMS` (`p = 2.49 × 10⁻⁷`) and beats both constituents `3/3` on `Pythia-160M` (`#1` at `16×`: `28.88`). On short-window `Qwen/Qwen3-4B` WikiText, QK-Norm compresses $R_g \le 8$ on `99.4%` of heads and unbiased `TopK-RMS` leads biased AM, flipping back to `PA-AM` on long-context `QuALITY`. (See companion preprint [operator-quotient-gauge-quantization](../operator-quotient-gauge-quantization/) for **Exp B Coupled EB-GQA `eb_coupled_vfreeze`**, which resolves the QK-Norm / GQA bottleneck and beats both `PA-AM` and `TopK-RMS` across all compression ratios!)

## Contents

| File | Description |
|---|---|
| [main.tex](main.tex) · [paper2_theory_backbone.tex](paper2_theory_backbone.tex) | Full arXiv-ready LaTeX manuscript and mathematical appendix. |
| [figures/](figures/) | Four vector PDF figures (`fig1_geometry_and_layer_trace.pdf` through `fig4_synergy_and_ablation.pdf`). |
| [lean/MomentMatchedAttention.lean](lean/MomentMatchedAttention.lean) · [logs/MomentMatchedAttention_lean.log](logs/MomentMatchedAttention_lean.log) | 9 machine-checked Lean `v4.33.0` + Mathlib declarations (`MMA.2` & `MMA.2b`, zero `sorryAx`, standard 3 axioms). |
| [PREREGISTRATION_E2E_RECORD.md](PREREGISTRATION_E2E_RECORD.md) | Frozen pre-execution empirical preregistration. |
| [code/e2e_kv_engine.py](code/e2e_kv_engine.py) · [code/run_qwen3_4b_master.py](code/run_qwen3_4b_master.py) · [code/make_figures.py](code/make_figures.py) | Reference PyTorch KV compaction engine, `Qwen3-4B` evaluation runner, and figure generator. |
| [results/](results/) | Complete empirical records (`results_e2e_small_confirm.json`, `results_qwen3_4b_wikitext_test.json`, `results_qwen3_4b_quality_record.json`). |

## Scope and prior work

Explicitly credits Attention Matching (Zweiger et al., `arXiv:2602.16284`), KVSlimmer (Liu et al., `arXiv:2603.00907`), Jiang–Jin (`arXiv:2603.27819`), SnapKV, KIVI, and KVQuant. Recorded `mit_am` numbers correspond to our faithful reproduction in `code/e2e_kv_engine.py`; exact upstream parity is disclosed as a reproduction scope boundary.
