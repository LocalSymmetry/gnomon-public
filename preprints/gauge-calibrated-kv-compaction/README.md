# Gauge-calibrated and prior-anchored attention compaction

**Working draft under review · LocalSymmetry / Gnomon · 18 December 2026**

[Read the PDF](gauge-calibrated-kv-compaction.pdf) · [LaTeX source](main.tex) · [Theory appendix](paper2_theory_backbone.tex) · [Frozen preregistration](PREREGISTRATION_E2E_RECORD.md) · [Lean source](lean/MomentMatchedAttention.lean) · [Build log](logs/MomentMatchedAttention_lean.log) · [Benchmark receipts](results/)

An attention cache contains past keys and values. To make it smaller, we replace many real entries with a few virtual ones. Matching the current output is not enough: the smaller cache should also respond appropriately when the next query changes.

**What the math says.** To match a first-order cross-covariance of rank `r` in the local model, at least `r + 1` virtual slots are necessary. The supplied Lean module covers the rank barrier and gauge identities (MMA.2 and MMA.2b). The curvature, logit-span and reference-query arguments are given separately in the written manuscript.

**What we changed.** When calibration queries do not constrain a direction, a zero-centered fit can erase it. The prior-anchored fit keeps the original selected entries as the reference in underconstrained directions. That protects those directions in the stated fitting problem; it does not guarantee arbitrary future-query accuracy.

**What we measured.** The paper reports nine WikiText-103 test configurations across three models. Its QuALITY pilot uses 179 questions from 12 distinct development passages on Qwen3-4B, not the full development set or the withheld test set. At 10× context prefill, the prior-anchored method answered 103/179 correctly versus 63/179 for our reproduction of MIT PG2, a gain of 22.34 percentage points. Simple attention TopK answered 100/179 and was about 2.34× faster at compaction in that same cell. The manuscript’s significance calculation is at question level. These are comparisons on the recorded configurations, not a general speed or quality ordering.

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
