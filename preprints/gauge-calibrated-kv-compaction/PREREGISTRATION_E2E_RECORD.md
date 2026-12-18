# Preregistration: End-to-End All-Layer KV Compaction & QuALITY Record Attempt (`PAPER2-E2E-2026-12-17`)

- **Date / Status:** 2026-12-17 PT — **FROZEN PRIOR TO ANY EVALUATION ON `WikiText-103/test` OR NYU `QuALITY` v1.0.1 `dev`!**
- **Quarantined Untouched Test Splits:**
  1. `data_cache/wikitext103_test_docs.json` (`57` official `WikiText-103/test` long articles `>= 4,800` chars; `0` evaluations prior to this freeze).
  2. `data_cache/QuALITY.v1.0.1.htmlstripped.dev` (`230` official NYU `QuALITY` v1.0.1 dev articles, `2,086` 4-way MCQs; only char-length metadata inspected prior to this freeze, `0` model evaluations or answer inspections).
- **Discovery Tuning Boundary:** All method formulas and hyperparameters (`lam_b = 0.02`, `lam_v = 0.02` for `PA-AM`; `needle_frac = 0.85`, `lam_v = 0.05` for `NBAC-Curv-PA`; `rg_thresh = 8.0` from `LLM-GAUGE-12`) were fixed exclusively on `WikiText-103/validation` docs `0..5` on `GPT-2` and `Pythia-160M`.

---

## 1. Methods Under Test (100% Locked, Identical Budget Per Ratio)

All methods keep identical `sink_len` initial tokens and `recent_len` trailing tokens intact, and compress the entire middle segment `[sink_len : T - recent_len]` into the exact same `mid_slots` slots simultaneously across **every layer** and **every physical KV head**:

1. **`full_kv`** — Exact uncompressed prefix KV parity reference (`verify_full_kv_parity` required `< 1e-3` NLL error on every model).
2. **`streaming_recency`** — Keep most recent `mid_slots` middle tokens (StreamingLLM / sliding-window baseline).
3. **`attn_topk_rms`** — SnapKV / H2O-style top-`mid_slots` middle tokens by RMS attention weight over `Q_ref` (zero bias).
4. **`attn_topk_max`** — Top-`mid_slots` middle tokens by max attention weight over `Q_ref` (zero bias).
5. **`mit_am_rms_pg2`** — Faithful implementation of MIT `arXiv:2602.16284` (`HighestAttentionKeysCompaction`, official `examples/qa_demo.py` recipe: `score_method='rms'`, `nnls_iters=2`, `bounds=[0.05, 20.0]`, `lstsq` around `0`).
6. **`mit_am_rms_ridge0`** — Stronger ablated MIT baseline adding zero-centered ridge (`lam = 0.02` around `0`) to isolate prior-anchoring from generic regularization.
7. **`pa_am_rms`** (**Theorem `MMA.10b`**, Prior-Anchored Dual-Ridge Attention Matching: anchors BOTH normalized mass weights `B` to `B_0 = 1` and values `V` to `V_0 = V_sel` with `lam_b = 0.02`, `lam_v = 0.02`, `score_mode='rms'`).
8. **`pa_am_max`** (**Theorem `MMA.10b`**, same with `score_mode='max'`).
9. **`max_nbac85_cent`** (Ablation: `85%` exact needles + `15%` mass-corrected centroid tail, no curvature, no PA refine).
10. **`rg_pa_nbac85_rms`** (**Unified Theorems `MMA.8 + MMA.2c + MMA.10b`**: zero-cost shift-invariant logit-span router `R_g > 8.0 -> pa_am_rms`, else `rms_nbac85_curv_pa` with `85%` needles + `15%` 4th-moment curvature-gauge `MMA.2c` virtual tail + prior-anchored `V_0` refinement).

*(On `GPT-2` and `Pythia-160M`, `mit_am_default` and `max_nbac85_curv_pa` are also logged for completeness.)*

---

## 2. Exact Evaluation Protocols

### Suite A — Untouched `WikiText-103/test` All-Layer End-to-End Perplexity
- **Models & Splits:**
  - `openai-community/gpt2` (`12` layers, `12` heads, learned positional embeddings): first **`32`** articles from `wikitext103_test_docs.json`, `prefix_len = 768`, `cont_len = 128`, `sink_len = 4`, `recent_len = 124`, `query_mode = 'recent'`, ratios `4x (160)`, `8x (80)`, `16x (40)`.
  - `EleutherAI/pythia-160m-deduped` (`12` layers, `12` heads, RoPE): exact same `32` articles, `prefix_len = 768`, `cont_len = 128`, `4x / 8x / 16x`.
  - `Qwen/Qwen3-4B` (`36` layers, `32` Q / `8` KV GQA, RoPE, `bfloat16`): first **`24`** articles from `wikitext103_test_docs.json` (having `>= 1,152` tokens), `prefix_len = 1024`, `cont_len = 128`, `sink_len = 8`, `recent_len = 120`, `query_mode = 'recent'`, middle length `896`, ratios `4x (224)`, `8x (112)`, `16x (56)`.

### Suite B — Official NYU `QuALITY` v1.0.1 `dev` Head-to-Head vs MIT `arXiv:2602.16284` (`Qwen/Qwen3-4B`)
- **Dataset Slice:** First **`20`** articles in `QuALITY.v1.0.1.htmlstripped.dev` (`~200` official 4-way MCQs, **ZERO article truncation** — full article prefill via `model.model(...)`!).
- **Compaction Settings:** `sink_len = 16`, `recent_len = 64`, compacting middle article tokens to **`10%` (`10x`)** AND **`5%` (`20x`)** under TWO query regimes:
  - **Regime Q1 (`context_prefill`, MIT's zero-extra-pass self-study protocol, `max_ref_queries = 512`)**
  - **Regime Q2 (`online_recent`, low-query streaming regime, `recent_len = 64` -> `256` pooled GQA queries per KV head)**
- **Scoring:** Deterministic single-pass 4-way MCQ letter log-probability (`A / B / C / D`) under Qwen3 chat template (direct answer, no thinking chain). Primary metric: exact MCQ accuracy (%) and paired McNemar / sign test vs `mit_am_rms_pg2`, `mit_am_rms_ridge0`, and `attn_topk_rms`.

---

## 3. Primary Preregistered Hypotheses & Falsification Conditions

- **Default Skeptical Expectation:** On unseen `WikiText-103/test` and `Qwen3-4B` GQA, end-to-end multi-layer error propagation could erase single-layer gains, or `mit_am_rms_ridge0` could match `pa_am_rms` once zero-centered ridge prevents catastrophic blowup.
- **H_E2E_1 (Elimination of `MMA.10` Catastrophic Collapse):** Across all 3 models (`GPT-2`, `Pythia-160M`, `Qwen3-4B`) and all ratios (`4x / 8x / 16x`), `pa_am_rms` and `rg_pa_nbac85_rms` achieve strictly lower aggregate PPL than `mit_am_rms_pg2` (paired Wilcoxon `p < 0.01`, win-rate `>= 75%` of articles) and strictly lower runtime than `mit_am_rms_pg2` for `pa_am_rms`.
- **H_E2E_2 (Prior-Anchoring Beats Zero-Centered Ridge, Theorem `MMA.10b`):** On `WikiText-103/test` at `8x` and `16x` across all 3 models, `pa_am_rms` beats BOTH `mit_am_rms_ridge0` AND `attn_topk_rms` (paired Wilcoxon `p < 0.01`). *Falsified if zero-centered ridge ties or beats prior-anchored `pa_am_rms`.*
- **H_E2E_3 (Gauge-Routed Curvature Dominance at Extreme `16x` Compaction, Theorems `MMA.8 + MMA.2c`):** On `GPT-2` `16x` (smooth low-$R_g$), `rg_pa_nbac85_rms` reduces `dPPL` by `>= 30%` relative to `attn_topk_rms` (`p < 1e-4`), and on `Pythia-160M` and `Qwen3-4B` `16x` (RoPE high-$R_g$), `rg_pa_nbac85_rms` beats both `attn_topk_rms` and `mit_am_rms_pg2` without catastrophic head failures.
- **H_QUALITY_1 (Public `QuALITY` Head-to-Head Record on `Qwen/Qwen3-4B`):** On official `QuALITY` dev (`~200` MCQs) at `10x` (`10%`) and `20x` (`5%`), `pa_am_rms` and/or `rg_pa_nbac85_rms` achieves **higher or matched MCQ accuracy at lower compaction latency** than MIT's exact `mit_am_rms_pg2` under `context_prefill`, and **strictly higher MCQ accuracy** (by `>= +5.0%` absolute accuracy or McNemar `p < 0.05`) under the online/low-query `recent` regime where Theorem `MMA.10` rank-deficiency bites hardest.
- **Kill / Honesty Condition:** Any failure on `Qwen3-4B`, `QuALITY`, or `mit_am_rms_ridge0` will be reported verbatim in Paper 2 without post-hoc tuning on test splits.
