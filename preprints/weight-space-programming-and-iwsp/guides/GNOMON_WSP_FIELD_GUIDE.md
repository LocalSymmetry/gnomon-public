# Gnomon WSP field guide

**Design the computation. Write it in weights. Make the judge try to break it.**

This playbook is for an LLM writing a small neural circuit and an engineer deciding whether it works. Use the companion **GNOMON_WSP_AUTHOR_BRIEF.md** as the clean author prompt. Keep this guide, previous solutions and locked probes with the experiment owner. The owner must complete the admissible-input recovery check in section 3 before allocating new measurements. A neutral comparison arm keeps its frozen prompt.

## 1. Choose the claim before choosing the network

[Sparks of Weight-Space Programming](https://rikiyat.github.io/blog/weight-space-programming/) demonstrated distinct capabilities: interpreting trained weights, editing trained networks, and writing some policies from scratch. Those are different experiments. In our lab, “direct” means the author writes the target network's parameters; the author model itself is pretrained. A universal approximation theorem does not say an author can discover, encode or verify a good approximation within its budget.

Label every run before launch:

| Lane | Author sees / can do | What the result can establish |
|---|---|---|
| One-shot direct | Task, frozen runtime, and optionally declared support; no performance feedback. | What one author invocation can write under that contract. |
| Validation-guided direct | Same, plus bounded feedback from development data only; author writes each revision, no parameter fitting by code. | What human- or LLM-guided selection can deliver under that budget. It uses data feedback; do not call it data-free. |
| Pretrained edit | A declared trained base, frozen comparison, and explicit allowed edits. | What the edit changes relative to that base, not from-scratch learning. |
| Hybrid | Example: fitted level plus an authored extrapolation term. | Whether the written component adds value to the full system. Not a direct/no-fit score for the hybrid. |
| Fitted or hand-coded | Optimization, empirical prototypes, retrieval, ordinary rules/search as specified. | A comparator or useful product option, not a disguised strict submission. |

A fixed, authorized handcrafted front end is allowed only if frozen before authoring and disclosed. A benchmark on 58 predefined features is a benchmark on those features, not raw-text reasoning. Literal constants or deterministic expansions from an approved grammar are fine. Executing a generated predictor, learning per-class prototypes from support by code, or silently importing embeddings changes the lane. If a deterministic formula would be simpler and exact, implement it as the reference. The authored version needs a real benefit.

## 2. Freeze four interfaces

1. **Owner → author:** task and tie/unknown semantics, allowed examples, graph ops, index convention, initialization, output schema, budgets and feedback. Supply tokenization examples and shape examples unrelated to the answer. Decide whether to let the author choose encoding/architecture. An open design search permits it; a matched architecture test does not.
2. **Author → compiler:** untrusted, inert data. Specify version, numeric ranges, tensor names/shapes, default values, sparse write ordering, duplicate rules, label order and resource caps. Use a deterministic parser, never eval or arbitrary generated code. Reject invalid or oversized inputs. Record raw and canonical hashes, compiler version, build result, active writes and effective coverage. Sparse declarations should reconstruct the exact tensor, not run a search.
3. **Compiler → runtime:** fixed dtype, padding and masking, shape convention, finite logits, stable softmax, supported context length and deterministic tie order. Make inference work offline with just the inputs, frozen runtime and artifact. Compare a small hand trace and independent reference forward pass; parity of implementation is not proof of behavior.
4. **Runtime → judge:** separate credentials or mounts as appropriate, frozen input/label manifest, sealed holdouts and no callbacks to the author. Freeze an exact reference, admissible actions/labels and all score definitions. Never give blind authors the judge repo, old winning weights, or hidden cases.

Keep failures separate: no response, parser failure, unsupported op/contract failure, valid but wrong, valid and passes. If you permit a schema retry, disclose it up front, give bounded schema diagnostics but no score, log content changes, and report first-pass and final validity separately. Do not rescue one arm by hand.

## 3. Test admissible-input recovery before adding measurements

**Required design check.** For each decision, name the allowed inputs, the exact values retained at the point of interest and the answer the task requires. Include side information, such as length and validity masks, only when the runtime receives it. A single object, a nonnegative integer histogram and a probability law can give different answers to this check.

Group allowed inputs by identical retained values. Can the requested answer vary inside one group? If a prompt arrives later, ask for every supported prompt. For a decision with ties, check that each group has a common acceptable action. With bounded noise, also consider inputs that can produce the same reported value. A null direction of a relaxed real-valued model is a place to look for a pair. Both members must satisfy the actual input rules.

| Record one outcome | What establishes it | Decision |
|---|---|---|
| Recoverable | A derivation or complete check on the declared domain | Test a decoder restricted to the existing readings. Compare its cost, precision and failure modes with the current readout. |
| Collision | Two legal inputs with equal retained values and incompatible required answers | Identify the first operation that merges them. If raw inputs remain accessible, try re-encoding at the same width before adding a measurement. Otherwise use an allowed fallback or narrow the claim. |
| Open | A search without a witness or a proof | Record the tested scope and the next discriminating case. Treat a proposed extra measurement as exploratory. |

**Keep information and implementation separate.** A fixed neural runtime might be unable to realize a decoder that exists on paper. If a channel is cheaper or more stable than that decoder, record the reason and compare both under the same budget. A mask that reads individual objects needs to run before the aggregate discards them.

**Example for the judge.** Encode each of three sites as a pair of bits with at most one set. Each pair allows 00, 01 or 10, giving 27 states. Map the six bits to signs. The 38 even and singleton sign measurements leave one dimension unresolved for real mixtures on these states. On the full 64-state cube they leave 26. On integer counts the number of remaining choices can shrink again. Verify the promise before using the smaller budget. The iWSP implementation note gives the calculation.

Write one contract card per decision with the observable cue, required relationship, output, nearest rival and unresolved case. A bag suffices for an order-invariant label when its counts determine that label. For a relation, bring the evidence together at an action token, pixel, entity or other shared anchor. Preserve competing hypotheses until the specified readout resolves them.

### Worked example with two stage lights

Compare “Dim the lantern; do not dim the spotlight” with “Dim the spotlight; do not dim the lantern.” Both directions are legal and have identical word counts. They require different lights, so this is a collision for the bag. If only the bag survives, no deterministic decoder can choose correctly in both cases. The following design uses the original token positions. At each **dim** anchor, route its attached object and local negation to the same position. For binary inputs a (this action), o (this object), n (local rejection), use:

~~~text
affirm  = ReLU(a + o − n − 1.5)
reject  = ReLU(a + o + n − 2.5)

affirm weights [1, 1, −1], bias −1.5
reject weights [1, 1, 1], bias −2.5
~~~

For (1,1,0) the channels are (0.5,0); for (1,1,1) they are (0,0.5). If action or attached object is absent, neither fires. Max-pool the bound channels separately for each object. Route “dim the small lantern” to unresolved if the only legal object slot is two tokens to the right; support that extra construction only after testing distractors and boundaries. This is an exact Boolean gate on its declared inputs, not a parser. Soft upstream features need an additional tolerance test.

| Probe | What should happen |
|---|---|
| Swap the objects, keeping the same tokens | The affirmative and rejection channels swap objects. Both labels must be right. |
| Reorder intact clauses | Same final answer. |
| Mention a third noun in an irrelevant clause | No false binding. |
| Negate the only action, omit its object, or place it out of supported scope | No affirmative binding on these fixtures; report rejection or unresolved according to the contract. |
| Disable the object routing output without refitting | The fixture requiring the attachment should fail or abstain. If it survives, identify a parallel route or shortcut. |

An attention head distributes mass even when no valid key exists. Use a supported mask, null key or independent validity gate. Test empty and ambiguous input, maximum length, padding, distractors, and boundary crossing. High attention weight alone does not certify a valid attachment. Check activations and score signs, not only the winning label.

## 4. Compose small circuits and audit their use

Prefer a few ample-margin primitives over a wide mostly idle network: equality/threshold, signed difference, gated conjunction, routing to an anchor, min/max, clipping, and piecewise slopes. Choose operations the runtime actually supports. Reserve a readout budget for strong bound evidence, penalties and noise; don't double-count many correlated cues. Compare scores in fixed units or under a declared perturbation model. If each of two output logits can move by at most ε, any clean margin above 2ε cannot flip to that rival under that bound. Test clipping, quantization, overflow, normalization and near ties on the deployment dtype. Don't make a margin look robust by scaling all scores and ignoring how error scales.

For each new block, record four things: **its job, a positive, an active hard negative, and what breaks when you remove it**. Then integrate and repeat those checks. Adding features, classes or experts can break old decisions even when each module passes alone. Record predicted-label coverage, per-class recall, active channels, tie-dependent correct answers, gate traffic and collisions. Inspect representative near misses. Report actual parameter storage and runtime; zero weights in a dense kernel do not buy speed.

If classes are authored in stages, let the author propose semantic groups, shared detectors and batch size where allowed. Freeze the groups or declare when changes are legal; keep a coverage ledger and replay earlier validation classes at every merge. Compare grouped, fixed-size and one-shot arms at matched task/example exposure and author budgets. For a mixture of experts, test oracle routing, each expert alone, the router alone where meaningful, and the assembled system. Track shared rivals, routes on hybrids and low-confidence inputs, score-scale mismatch and fallback. A router may not use labels or features unavailable at inference. These are experiment designs, not demonstrated superiority of grouping or MoE.

## 5. Refine on validation without training on the test

- First create group-aware **support**, **development**, and **sealed test** partitions. Split before authoring by the unit that can leak: recipe, graph family, episode/opening and symmetry, patient/source document, generator template, or image near-duplicate groups. No exact duplicates across partitions. Public splits may have been seen in author pretraining; add fresh, genuinely unseen families and report contamination uncertainty.
- For a 30–40-round arm, lock total calls, feedback form, metric, deterministic tie-break, stop condition and one-shot baseline. Separate compile-only fixes from score feedback. Give just approved development feedback, ideally per-family failures and a few allowed diagnostics. Keep exact locked rows, logits, metrics and file paths out of feedback. Use an identical policy across arms.
- Round 0 is the first complete pack. Each round: propose one named change, predict a behavior and a risk, compile, score development, retain or reject according to the frozen rule. Log all attempts, including rollbacks. Select the final candidate using development data only. Repeated dev queries can overfit even without gradients. Check a sealed transfer split once; if it informs another revision, label it used and obtain a fresh test for the next claim.
- When testing a guide or panel, compare isolated neutral and guided authors under the same runtime, support, budget and retry rules. Prespecify the endpoint, practical margin and ordinary-performance guardrail; first test that a disjoint pilot has headroom and is not at floor/ceiling. Give reasons and decisions only, not private reasoning. Multiple rounds within a run are not independent authors. Log model metadata, realized tokens/time, and duplicate canonical weights and behavior fingerprints; repeated outputs limit inference even if thread IDs differ.
- Keep an unassisted strong baseline, a same-information trained baseline and a full-data comparator where relevant. Label published scores with dataset, split, pretraining, allowed data and metric; if protocols differ, show them as context only. Compare fixed-checkpoint predictions with paired units (e.g. cluster bootstrap by recipe or matched opening), and separate that uncertainty from across-author variation. Report both intent-to-attempt results and accuracy conditional on validity.

## 6. Choose a judge for the domain

| Domain | Primary checks | Failure that should change the design |
|---|---|---|
| Language: TREC coarse question type; BANKING77 banking intent | Top-1, macro-F1, per-label recall; both-right on same-token reversals and stability to irrelevant mentions. | High accuracy with zero both-right means no evidence for the target binding. Match scope first, then revisit the lexicon. |
| Vision: binary geometry, CIFAR-100 or ImageNetV2 | Top-1/top-k, predicted-label coverage, ties, confusion by superclass; matched shifts, noise and same-pixel-multiset spatial reversals. Check all output rows are active. | One-label collapse or unused class heads. Fix representation and score balance first. Compare CNN versus ViT only under matched access to relevant spatial information and comparable resources. |
| Games | Independent oracle, legality before engine masking, best-action rate or regret, paired full-game results on held-out openings, end-to-end latency. | Passing immediate wins/checks but losing games. Compare against exact search or strong heuristics, not just weak trained baselines. Keep movement, laws and safety in the engine. |
| Tabular regression | MAE in original units, regime-specific/group-weighted error, boundary cases; predicted change within a matched entity as well as absolute level. | Good in-range value but wrong extrapolation. Compare against a simple domain curve and fitted baseline, separately score a hybrid. Only impose monotonicity if the task justifies it. |
| Clinical/medical text research | Classwise recall and macro-F1 plus accuracy, explicit unknown/maybe checks, leakage-safe splits, relevant clinical adjudication before any use. | Accuracy improves while “maybe” disappears. A bounded feature circuit is not evidence of general medical reading or suitability for clinical decisions. |
| Graph screening in Gnomon | Exact structural oracle, graph-family/relabeling holdout, known negatives, packing + p50/p95 latency, zero unjustified candidate drops. | Apparent speed advantage disappears after packing, or a relabeling changes the answer. Keep exact traversal and Lean authoritative. |

For any domain, score a diagnostic family with its declared reversal, invariance and out-of-scope examples. Use no-refit ablations such as attention-off, clamped input, shuffled geometry, or removal of a named contribution. A global ablation shows reliance on the removed computation; it does not identify which relation it represented. A targeted intervention and an independently designed counterexample narrow the interpretation. Exhaustively checking a finite scope certifies only that scope.

## 7. What our evidence says to do differently

- **Test the decoder before buying a sensor.** In the December 16 hybrid replay, counts, clipped first moments and sentence length determined all 500 TREC test profiles at the requested resolution once we enforced integer slot constraints. Decoding the existing readings before applying the full trained head recovered its 424 correct answers, versus 414 for a linear head on those readings. Prepending “please” cut the full model to 222. On Banking77 with all 77 classes represented in training, the bag alone beat the full position model by 146 correct answers out of 3,080. These reused splits support a diagnostic, not a general promise of accuracy. See Gnomon-iWSP-Benchmarks.md.
- **Small feasible tasks first.** Author A and Author B each passed 8/8 bounded assignments; Author C passed 1/8 and was exact on its completed vision task. Measure delivery separately from behavior. This was a small pilot, not a general model ranking. [Pilot report](this preprint package/blob/main/docs/REPORT.md).
- **Demand order-sensitive controls.** On coarse TREC, one Author A circuit got 459/500 versus 444/500 for our full-data SVM; 10/12 reversal pairs versus 0/12. Attention-off got 154/500. The paired two-sided test was p=.096; this is a point win, not general superiority. On BANKING77, Author A beat the same-support SVM, not the full-data SVM. In one guide pilot bank run, a named contribution was needed for 24/48 correct pairs, but the run did not replicate across both banks. [Benchmark ledger](this preprint package/blob/main/docs/BENCHMARK_LOG_2026-12-10.md).
- **Separate the engineering check from the guide experiment.** We require the recovery check in design reviews. Whether showing a longer guide to a blind author helps is an empirical question. A larger Author A comparison never cleared its adoption gate: every arm got zero locked pairs right, and identical artifacts recurred. Author B's synthetic study hit ceiling in both arms; one exact artifact still had many ties. Treat both as reasons to change the challenge, not as proof of equivalence or a general benefit from panels or more thinking. [Circuit guide and evidence](this preprint package/blob/main/docs/CIRCUIT_ENGINEERING.md) · [Author B checks](this preprint package/blob/main/docs/CIRCUIT_ENGINEERING_SOL_VALIDATION.md).
- **Don't equate a big shape with a big computation.** Tiny authored CNNs often did better than full authored ResNet artifacts on our Imagenette comparison, but size, contracts and effective mechanisms varied. On ImageNetV2, Author B's ViT scored 41/10,000 versus the ResNet's 24/10,000; it had 3,421 top-score ties and only 70 active output rows. Neither establishes an architecture effect or competitive vision. In the fixed CNN CIFAR-100 comparison, one photo/class gave 386/10,000 top-1 vs 420/10,000 with names only, with slightly better top-5. More examples didn't settle the problem. The four later interrupted Author A trials are partial validation records, not final benchmark scores. [Vision and disclosure ledger](this preprint package/blob/main/docs/BENCHMARK_LOG_2026-12-10.md).
- **Separate learning a rule from winning the whole task.** In concrete-strength extrapolation, the frozen hybrid used a trained level plus an authored age response. On 20 author-unseen recipes it had 4.37 MPa late error versus 5.58 for fitted trend+trees; the pure authored level was worse, and the hybrid point comparison did not establish a repeatable win. A same-recipe change error asks a different question. On the 47-recipe late test, one 31-round guide trajectory beat one plain trajectory on late error, but the guide's first program was already the best of its 13 candidates evaluated there; don't attribute the gap to iteration. Next test on a fresh task with a different response shape. [Frozen study and follow-up](this preprint package/blob/main/docs/BENCHMARK_LOG_2026-12-10.md).
- **Don't substitute a benchmark slice for the product.** Author A hit 94.0% best action on the Connect Four End-Easy set, depth-4 search hit 97.8%, and the separate matches favored depth-4. Our independent MinAtar replay preserved the published edits and averaged per game; results were favorable relative to published PPO on Breakout, not across all three games. Match the real deployment goal. [Game and paper replay ledger](this preprint package/blob/main/docs/BENCHMARK_LOG_2026-12-10.md).

## 8. The handoff and release checklist

**Before authoring**, freeze the task, admissible inputs, retained readings, recovery outcome, lane, controls, split hashes, budget, metrics and reserve test.  
**Before scoring**, check the frozen artifact hash, schema receipt, activation fixtures, reference parity, label and action coverage, and redacted log. Replay the decoder without raw-input access. Test a boundary violation and any new measurement at its actual collection point.  
**Before a claim:** ordinary score, fresh transfer, contrasts, ablations, uncertainty, actual author cost, failures and adverse cases. State the smallest claim that survives.  
**Before deployment:** start in shadow mode; compare complete end-to-end cost at the same hardware and batch. Set the false-negative/illegal-action budget, explicit abstention policy and fallback. Keep deterministic system authority and rollback. In Gnomon a pack may prioritize candidates, never certify a theorem or replace exact checking.

### Minimal run receipt

~~~text
Task / protocol version:
Claim lane / inference dependencies:
Admissible inputs and enforced promises / retained values and side information:
Target / prompt family / tolerance / ties:
Recovery status (recoverable, collision, open) / evidence and scope:
Existing decoder / same-width alternative / raw access needed / reason for any new channel:
Extra readings, bits and compute / reconstruction errors / task flips under shift:
Author model metadata / prompt hash / support manifest:
Compiler, runtime, input and judge versions / split manifests:
Calls, round/retry limits, actual tokens, wall time and cost:
Valid first / final attempts; unique artifacts and behavior fingerprints:
Original artifact hash / canonical hash / active slots and label coverage:
Baselines / ordinary, contrast and transfer endpoints:
No-refit controls / uncertainty at case and author levels:
Decision (advance, revise, keep as exploratory, or use ordinary code):
Known limits and the smallest test that could change the decision:
~~~

**First exercise for a new team:** Run the stage-light positive, swap, irrelevant mention and unknown cases by hand. Have the judge corrupt one numeric row and inject one tie. Then do the same discovery cycle on an unrelated fresh task. Only after the judge catches both faults and the neutral pilot leaves headroom should you spend a full guide-versus-neutral budget.
