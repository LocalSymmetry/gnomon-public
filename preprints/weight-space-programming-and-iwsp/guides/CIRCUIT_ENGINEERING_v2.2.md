# Circuit engineering for weight-space programming
**Field guide v2.2 · Gnomon / WSP · 22 chapters**

A useful circuit preserves the distinctions its task needs. Before adding a channel, check what the existing readings already tell you about the inputs the system can actually receive.

**Try this first.** Compare “Dim the lantern; do not dim the spotlight” and “Dim the spotlight; do not dim the lantern.” Both have the same token counts. A bag of words cannot tell which lamp to dim. A different question, “Are both lamps mentioned?”, can be answered from that same bag. Always name the decision before declaring information lost.

**What changed in v2.2.** Admissible-input recovery is a required design check. Give a decoder, exhibit two valid inputs requiring different answers from the same readings, or mark the issue open. A rank calculation helps locate a possible failure. The input rules settle whether it can happen.

**How to use the guide.** Pages 2–4 give the pilot, the no-training boundary and the decision contract. Pages 5–6 introduce the recovery check and a six-hinge example. Pages 7–14 build and test binding circuits. Pages 15–19 cover writeout, diagnosis, other domains and review. Pages 20–22 describe the experiment, the author handoff and the release decision.

**Evidence so far.** One Author A run built a binding that survived an intervention test. Another run with the same guide missed it. In the Author B check both the principles and neutral arms solved all eight small tasks. One exact circuit relied on a tie. [Full paired report](CIRCUIT_ENGINEERING_VALIDATION.md). The original deployment target uses directly authored weights. The trained-head example on page 6 is a separate diagnostic.

# What actually happened
Six fresh Author A writes: two BANKING77 pairs and one coarse TREC pair, v1 guide versus no guide, same support and decoder, one equally allowed schema-only retry with no scores. Configured effort was the same; realized effort was not. A prior TREC model that got 10/12 diagnostic pairs right is not a control in this pilot.

~~~text
Comparison      Official correct        Shadow correct      Both sides right
BANK 1          2288 → 2339 / 3080      1132 → 1138 /1540   0 → 24 /48
BANK 2          2348 → 2276 / 3080      1157 → 1117 /1540   0 →  0 /48
TREC            457  → 460  / 500       199  → 189  /240   0 →  0 /12
~~~

First-pass schema validity was **0/3 → 2/3**; all six eventually validated. This is worth measuring again, not evidence that format was the cause of the score differences. The accepted responses also differed in length. A comparison of score conditional on successful writeout risks hiding the practical cost of failure.

**What earns a place in the pattern library.** In BANK 1 only, all 24 successful pairs stayed correct when the clauses changed order, covering two of three verb families (12, 0, 12). Zeroing attention, removing the readout contribution of the timing-with-transfer feature, or separately removing the pooled transfer feature each took the pair score to zero, with no refit. This is useful causal evidence about these frozen computations on these probes. It does not establish broad scope understanding, rule uniqueness, an average guide effect, or that the contrast pairs represent ordinary banking requests.

**The immediate lesson.** Preserve the successful interaction and test whether it survives new wording. Don’t paste the successful benchmark-specific lexicon into the next guided arm. That would test reuse of an answer, not reuse of a principle.

# What we mean by no training
Separate the **author**, **compiler**, **runtime**, and **judge**. The author reads labeled support and emits declarative constants. The compiler maps that declaration into tensors using a documented, frozen grammar. The runtime performs the allowed tensor operations. The judge alone can see locked labels and evaluate the frozen artifact. Record which of these four boundaries you changed.

**Allowed in the strict lane:** a pretrained author; fixed tokenizer/normalizer; literal numeric embeddings, offsets, weights and biases; supported ops; deterministic compilation; author choice of patterns when the protocol allows it; inspecting specified support examples. Record every input to the author.

**Not allowed in the strict lane:** gradient or gradient-free parameter fitting by code, imported pretrained tensors, author-written preprocessing or executable inference, test labels or scores going back to the author, retrieval, stored labeled examples as a lookup table, and hidden solver calls. A separately permissioned, disclosed search or calibration experiment can be useful. It does not inherit the strict-lane label.

**Boundary example.** The author specifies one literal coordinate for “lantern-like noun”; the compiler places it at a known index. That is an authored embedding. Building a per-class histogram by running over support images and choosing thresholds to maximize labeled support accuracy is fitting, even if no gradients are used. A fixed Sobel feature is acceptable only if the specification explicitly includes it before authoring; otherwise it silently changes the runtime.

**Auditor’s test.** Delete everything except the frozen runtime, graph declaration, tokenizer, and inputs. Inference should still work. Separately verify that the emitted constants contain mechanisms rather than a match table of support or test strings. Audit evidence can reduce leakage risk; it cannot certify that the pretrained author never saw a public benchmark.

# A decision contract before a circuit
Start with something a human can settle from the input. Write down the requested action, its object, which local condition matters, the nearest rival, and what the observable evidence cannot distinguish. Reference the actual benchmark label definitions. A human-language paraphrase is a hypothesis until it agrees with the annotation policy.

**Running toy.** Choose which lamp to dim in a stage direction. Both objects appear; only one is affirmative. “Comment on the lantern; dim the spotlight” is a mention versus action contrast. “Do not dim either lamp” is neither lamp, not “whichever was mentioned first.” An example with an unresolved pronoun should fail the binding probe even if a forced-choice classifier still emits a label.

~~~text
Action: dim.  Objects: lantern, spotlight.
At each dim: identify its object and whether dim is locally negated.
Required output signals: affirmative(object), rejected(object), unresolved.
Strong near miss: same words, swap objects between the two clauses.
Invariance: reorder intact clauses or add an irrelevant mention.
Unsupported: distant attachment, ellipsis or coreference, unless implemented.
~~~

**Multiple labels are allowed inside the network.** “Dim the lantern and spotlight” may activate two correct bindings. If the dataset wants exactly one label, distinguish “the binder found two” from “the readout adjudicated between two.” Flattening everything into a single forced choice destroys the diagnostic.

**Contract test.** Specify a positive, a near neighbor and an unresolved case with expected activations and decisions. Check that the scorer agrees. Apply the recovery test on the next page to the actual readings before choosing new weights or channels.

# Test admissible-input recovery
**Required before adding measurements.** Write down the actual inputs the system can receive, the readings still available at the decision point, and the answer each allowed prompt requires. Include length, masks, precision and known totals only when inference has access to them. A constraint observed in a few examples needs a separate guarantee.

Group legal inputs that give the same retained values. If every member of a group requires the same answer, the readings contain enough information for that group. For ties, require a common acceptable action across the entire group. With bounded error, consider all inputs that could give the same reported readings.

~~~text
Record one outcome for the specified task and input range.

RECOVERABLE   Give a derivation or complete check. Try a decoder that
              receives only retained values. Test its cost and precision.

COLLISION     Show two legal inputs, the same readings and a prompt
              requiring different answers. Find where the inputs merged.

OPEN          State the scope checked and the next discriminating case.
              A failed search for a collision is inconclusive.
~~~

**If a collision survives,** try changing the encoding at the same width while raw inputs remain available. A gate that reads individual objects must run before pooling discards them. If access has ended, use the agreed fallback or narrow the claim.

**If a decoder exists,** check the runtime. A cheaper or more stable measurement can still be worthwhile. Compare against the decoder on the same legal inputs and record why the extra measurement earns its cost. Separate added scalars, bits, nonlinear operations and latency.

**Judge check.** A signed difference invisible over the reals may be impossible between two actual inputs. Check integer counts, occupancy, valid states and joint constraints before treating a missing dimension as a required channel.

# Count what the decoder can recover
A word can occupy each of the first three positions at most once. Later occurrences share a tail bucket. For each word observe the count n and the sum M of its position weights (0, 1, 2, 3, 3, ...). A later prompt asks which word came first.

**Recoverable without new readings.** In ABCA, A has n = 2 and M = 3. A alone could occupy the first and last slots or the two middle slots. B and C each occur once, with moments 1 and 2. They fill the middle slots, forcing A to come first. The other words resolve the ambiguity.

**Collision.** In ABBA and BAAB, both words have n = 2 and M = 3. The first word differs. With the original positions still available, change only the first weight to −1. The count and new sum M′ give z = 3n − M′. It equals four times the first occupancy bit plus twice the second plus the third. The tail count is the remainder.

~~~text
Inputs   exact count n and the reweighted sum M'
Hidden   J[i] = ReLU(z - i), i = 1 through 6, with an affine skip
First    a = J[3] - J[4]
Second   b = J[1] - J[2] - J[3] + J[4] + J[5] - J[6]
Third    c = z + 2(-J[1] + J[2] - J[3] + J[4] - J[5] + J[6])
Tail     n - a - b - c
~~~

For A in ABBA, M′ = 2 and z = 4. The decoded profile is (1, 0, 0, 1). For A in BAAB, M′ = 3 and z = 3. It becomes (0, 1, 1, 0). Test all eight codes. This uses two scalars per word and changes the required range. It cannot repair an already stored collision. Arbitrary fractional inputs and the order inside the tail are outside the contract.

**Try the old readings first.** Only deficit 3 in the old code 3n − M admits two occupancy patterns. Enforce one word per available slot. On 500 TREC questions those constraints uniquely fixed every requested profile. The decoded features with a trained head got 424 correct. A linear head on the old readings got 414. Prepending “please” dropped the full model to 222. This hybrid replay tests recovery and fragility separately.

# Choose where the evidence meets
An **anchor** is the position where supporting facts are combined. At the “dim” token, read an object slot to the right and a negation slot to the left. Combine them with a local indicator that this token really is the action. Only then take the maximum across positions. If the question head carries more useful local cues than the object, anchor there instead. Do not let the author assume the anchor choice is innocuous: it specifies what relationships are easy or impossible.

**By hand.** With tokens `[do, not, dim, the, lantern]`, the anchor is index 2 (zero-based), expected object at index 4 and negation at index 1. `[dim, the, lantern]` gives the same +2 object slot but no valid −1 negation slot. Treat the latter as explicit absence within this template, not a pointer wrapping to the end of the sequence.

**Counterexample.** In `[dim, the, small, lantern]`, offset +2 points to “small”. The circuit must not confidently guess a noun, even if “lantern” appears later. Add +3 as a separate validated pattern only if it handles “dim the small spotlight; mention the lantern” and is not permitted to jump a clause boundary.

**What to log.** For each anchor, the selected token or attention mass by offset, the candidate object value, the local polarity value, and whether the complete conjunction fired. Mark the earliest divergence from the hand trace. Looking at only the winning label cannot tell whether routing was right.

**Design move.** For any proposed new scope rule, preserve the original test and add one boundary-crossing negative. More coverage is a debt unless a rival case shows what the larger receptive field must ignore.

# A head selects something even when nothing fits
Softmax makes weights sum to one. Without masking or a defined null/validity path, the best available candidate gets weight even if all candidates are wrong. A peak attention weight of 0.99 is a routing preference, not a probability that a valid object exists.

**Numerical exercise.** One intended candidate has logit 8 and 31 distractors have logit 0. Its weight is `exp(8)/(exp(8)+31) ≈ .990`. At logit 4 it is only `.638`. An additional incorrect noun can introduce a competing logit near 8; now the intended mass can fall to roughly one half. A brittle threshold that survived three tokens may fail on a longer sentence.

**Three legal ways to represent no match.** Use a fixed mask if the frozen runtime supports it; use an explicit null key with zero value and a credible preference when no candidate is valid; or gate the received value using an independent check of offset, boundary and object type. Don’t add a new operation by naming it in the prompt. In a pure numeric attention block, a high-quality null route still needs a finite-margin test against all allowed distractors.

**Tiny acceptance suite.** At maximum supported length, compare (1) correct object at the right offset, (2) no noun at that offset but the same noun elsewhere, (3) two candidate nouns, (4) first and last positions, (5) repeated punctuation and (6) mixed casing after normalization. Measure the actual received value, not just which attention entry was largest. Check that padding contributes neither evidence nor false absence.

**Scope limit.** A position and content rule can cover several specified constructions. It is not a parser merely because it uses attention.

# Bind, then pool: a literal construction
With binary (a) for “this position is a dim action,” (o) for “the chosen object is attached here,” and (n) for “this action is rejected,” ReLU gives the two gates below. Repeat for each object; preserve channels until after composition.

~~~text
affirm  = max(0, a + o − n − 1.5)
reject  = max(0, a + o + n − 2.5)

Near a dim token         a o n     affirm reject
affirm lamp              1 1 0       .5     0
reject lamp              1 1 1        0    .5
lamp mentioned elsewhere 0 1 0        0     0
action with no object    1 0 0        0     0
~~~

This is AND with a half-unit margin. If all three inputs have independent absolute error at most `.10`, the active preactivation stays at least `.20` and the hardest inactive preactivation stays at most `−.20`. If real head outputs violate those bounds, the gate must be retested. For nonbinary signals with asymmetric errors, calculate the bound using each weight times its input error. Never infer a safe threshold from the toy binary numbers alone.

**Manual trace.** In “do not dim the spotlight; dim the lantern”, the four post-max channels in order (affirm lantern, reject lantern, affirm spotlight, reject spotlight) are `[.5, 0, 0, .5]`. Swap the nouns and they are `[0, .5, .5, 0]`. A clause permutation does not change these max values. Pool first, however, and both examples give the same presence values. Once that collision occurs no downstream deterministic readout can split them.

**Check the other extreme.** If two distinct affirmed lamps are present, max per object preserves both. If a repeated event count matters, max loses multiplicity. Design a separate count signal only when the contract calls for it.

# Negation, rejection, and unknown are different
If the score for “lantern is requested” is zero, the circuit might have found a rejected request, no mention, a malformed phrase, or a routing failure. Only the first warrants a contradiction penalty. An arbitrary negative word anywhere should not veto a positive near neighbor.

**Case set.** “Dim the lantern” activates affirmative. “Do not dim the lantern” activates rejected. “Someone mentioned the lantern” activates neither. “Dim it” activates an action but cannot resolve the object under the toy contract. “Do not dim the spotlight; dim the lantern” activates rejected spotlight and affirmative lantern. If both affirmative and rejected fire for the same object, expose a conflict state or choose a documented precedence rule; do not silently treat it as absence.

**Numeric test.** With affirmative flag (A) and rejected flag (R), a readout can weight them as `2A − R`. For `(A,R)=(1,1)` this yields +1, even though the evidence conflicts. If contradictory instructions should instead abstain, add a conflict detector before ranking or let the application abstain according to its policy. Rescaling the negative coefficient happens to change this example, but is not a robust proxy for an explicit conflict policy.

**Small reversing check.** Move “not” to a different anchored action without changing the token multiset. Positive and rejected states should swap only for the relevant object, not disappear globally. Add a paraphrase with a negation outside the allowed local grammar and ask the judge for uncertainty, not fictional generalization.

**Benchmark constraint.** If the standard has no unknown label, keep official top-1 unchanged and report separate abstention coverage and conditional risk. Do not count a skipped difficult case as a correct official prediction.

# A score interface that survives assembly
A specialist can rank its own classes perfectly and still never win globally. Suppose the two banks report `[8,7]` and `[3,1]`. The first bank wins with argmax. Add four to both entries in bank two and its top class still loses; add six and it wins. Nothing about within-bank ranking changed. For incremental vision heads and language label families, this is a software interface problem as much as a feature problem.

**Declare a unit, not just a range.** For a bounded 0–1 flag, a readout can reserve at most +1 for lexical nomination, +3 for confirmed local binding, −2 for explicit contradiction. Cap or max duplicate lexical evidence; otherwise four weak flags can outweigh a complete binding. These numbers are illustrative fixed constants, not estimated posteriors; reserve the same meaning for +3 across banks. When no supported evidence exists, branch logits should stay at a declared baseline.

**Counterexample.** All heads may output numbers in [0,1], yet one bank is almost always ≥.9 while others rarely exceed .4. Numerical range alone does not make evidence comparable. Test single-head ranking, winners under full competition, and old-to-new theft separately.

**Real no-fit test.** On the fresh CIFAR holdout, standardizing each ten-score group per image improved fine top-1 **555→657 / 10,000**, but correct group routing fell **1,222→1,128**. Within-group ranks were unchanged by construction. This failed the prespecified two-endpoint gate. Don’t mistake a forced routing improvement for learned features, and don’t retune the transform on that holdout. A fitted calibration method is a separate experimental lane.

# Build a probe the shortcut cannot pass
A same-token pair rules out an unordered bag if its two labels differ, not every order shortcut. “Dim the lantern; do not dim the spotlight” can be solved by “choose first noun.” Reverse the clauses, then let a *third* noun be a mere mention. To hold frequency fixed, enumerate the roles and orders, not just punctuation variants.

**Work it out.** Three objects, three roles (affirm, reject, mention), three clauses. Six role assignments × six clause orders = 36 cases. Each fixed noun order can coexist with six distinct correct role assignments. A deterministic strategy that only takes noun order can get at most six cases right; one fixed role assignment across the whole set also gets six. A role-aware local implementation can get all 36. This argument is about the designed orbit, not unknown natural language.

**What was replayed.** The judge-side reference hit 36/36 affirmative-and-rejected assignments in the same relative-softmax runtime; zeroing its heads gave 0/36. These are intentionally simple constructed clauses, not a result for either author arm. If an author gets the exact test script or literal strings before freezing, the orbit becomes a smoke test, not fresh evidence.

**Fresh probe recipe.** Cross intact clause order, which role changes, distractor placement, scope markers, attachment distance, and unseen lexical families. Hold out at least one family of form changes as a unit. Label by a tiny generator plus independent audit or agreement check; reject ambiguous prompts rather than letting English judgments depend on a preferred model. Report results by family and in macros, not by counting repeated templates as independent discoveries.

# Follow the signal through the readout
For an intended class (y), define the operative margin as its logit minus the largest other logit. A positive signal in an internal channel is neither necessary nor sufficient for a positive margin. A classifier can fire for the right concept and still choose a near neighbor that gets a bigger boost elsewhere.

**One freeze, four views.** Record the target and leading rival, raw margin, per-feature contributions to both, and the counterfactual margin after silencing only the named contribution. Trace both swapped cases. Example: a binding feature adds +2 to the target and +1 to the rival. The margin gain is +1, not +2. If the unbound margin was −1.3, the target still loses by .3; component accuracy can be high while the full decision never improves.

**BANK 1 case file.** In the successful guided graph, a local timing word and attended transfer context combine in `whentr`. Canceling its readout contribution collapses the pair score from 24 to 0. A separate ablation of pooled transfer concept contributions also takes it to 0. Those operations identify necessary contributions within that graph and test; they do not distinguish every rival explanation. The relation may fire only on known words. It may still use an unintended co-occurrence on the probe templates. Global attention zeroing is useful as a stress test, but is less specific than the individual contribution intervention.

**Count ties, even when the labels are correct.** If the correct class beats its nearest rival by gap d and every logit can move by at most ε, the worst-case gap is d−2ε. Require d>2ε only against a justified error budget in that artifact's units. Under the stated tie rule, an exact diagonal classifier tied on 28,561 of 65,536 boards. An empty-board game choice also flipped under a small injected logit change. Neither perturbation was measured device noise; raw margins aren't comparable across rescaled graphs.

**Measure losses as well as rescues.** On an ordinary held-out set, report wrong→right and right→wrong alongside the net. For diagnostic pairs, count both sides correct and count exactly one correct separately. Always perturb without refitting. If you make an ablation that shifts overall logit bias, consider a matched control perturbation of similar magnitude and report its effects rather than crediting a global collapse to a specific relation.

# Separate vocabulary from composition
A composed rule may be absent from the graph, present but starved of input, or present and cheated by the readout. Start the debug trace at the tokenizer. After NFKC/casefold word/punctuation normalization, curly quotes, apostrophes, and punctuation can affect the symbols seen by a model. A literal entry spanning multiple tokens never reaches a single-token lookup; reject it at validation rather than adding a secret tokenizer exception.

**Three intervention levels.** First, inspect real embeddings for each positive and negative word. Second, feed a judge-only ideal concept input to the frozen composition module, leaving everything downstream unchanged. Third, inspect the actual readout with and without that module. If the ideal concepts rescue the missed family, vocabulary or routing is upstream of the failure. If the relation still fails, debug the scope circuit. If the feature now fires but the label loses, debug score competition.

**Worked split.** Suppose “dim” gives action=1 and “lower” gives action=0. On “lower the lantern” the faithful gate outputs 0. Temporarily inject action=1 at “lower”: if that produces .5 and the right label, there is support for missing lexical coverage. On “lower the lantern stand” an ideal “lower” action code still must not hallucinate a lamp object. Adding the new synonym can expose a second, independent attachment bug.

**Evidence boundary.** Judge-only ideal activations are an oracle, never a full-model score. A frozen pilot run that covered two of three verb families is a reason to perform this test, not proof that the third family is a dictionary issue. Hold out entire synonym families and constructions. Known-word/new-grammar and new-word/known-grammar results answer different questions.

# Keep the writeout boring
Reserve the complicated work for deciding what evidence means. Emit the constants in the smallest documented format with deterministic compilers and explicit checks. Use stable names for concepts, head outputs, features and label mappings. If the harness permits templates or macros, document their exact expansion and show the numeric tensors they produce. If it does not, never answer with unexplained shorthand.

**Compiler gate in order.** Parse the submitted artifact; enforce exact keys, types, tensor shapes and sizes; reject duplicate keys and indices; verify finite scalars and runtime dtype conversion; normalize each declared lexical token through the frozen tokenizer and reject multi-token entries or collisions; resolve all feature references; require exactly the published output labels and order; evaluate a shape and finite-value smoke input; freeze and hash the accepted artifact and compiled weights. “All labels declared” and “all labels ever win” are separate reports.

**A useful failure.** Declare a rule named `timing_transfer` but point the readout at `timing-transfer`. The fix is a reference repair, not an opportunity to see the score and pick a better feature. For a truly format-only retry, compare accepted fields with the first recoverable parse and record semantic diffs. If the invalid artifact cannot be parsed, report repair fidelity as unverified. In an earlier BANKING77 language run, a no-score retry changed 22 concepts and three label entries despite the repair intent. “No score feedback” is not the same as “unchanged design.”

**Matched budget.** Retain counts of prompt/answer tokens, estimated cost, wall-clock time, attempts, and first-error categories for every author run, including noncompletions. Distinguish context limits from schema errors and authored logic mistakes. Do not ascribe the v1 first-write gap to any specific error class without the logs.

# Run the diagnostic ladder
Start with the cheapest discriminating test. Compare the existing decoder, any proposed measurement and the direct reference under a matched shift. Report reconstruction errors and changed decisions separately.

~~~text
0. Check labels, shapes, references, finite values and tokenizer.
   Replay the recovery certificate or collision at the specified input.
   Remove raw access from the decoder. Check a broken input promise.
1. Local: positive / near negative / out-of-domain / attention placement.
2. Relational: equal-bag switch, clause order, and independent distractor.
3. Interface: compete with the closest rival; compute both signed margins.
4. Composition: same circuit after full assembly, named no-refit intervention.
5. Generalization: untouched family and ordinary held-out examples.
~~~

**Exercise.** Suppose clause swaps pass when the pair contains “when” but fail with “how long.” If `how long` is stored as a single literal token, a static trace already gives a plausible cause. If the phrase tokenizes as intended and the anchor binds the correct object, stop rewriting the tokenizer. Inspect the phrase detector and readout. Then try one known-word/new-form pair and one new-word/known-form pair to separate the two hypotheses.

**Publish a pattern card, not a hunch.** Write: problem; exact runtime preconditions; inputs/outputs and shape; tiny positive and numeric trace; strongest rival with a rejecting negative; declared uncertainty boundary; named intervention; whole-model effect and losses; what has not been tested. Grade statuses: proposed, reference-replayed, authored-instance, replicated-across-writes, transferred-to-new-family. The stage-lighting module is reference-replayed; the timing-to-object result is an authored-instance on two lexical families. Neither is yet a portable recipe with proven average gain.

# Vision: spatial binding, not just a bag of patches
The same information-loss argument applies to images. A red pixel and a round outline can be detected correctly but belong to different objects. Build relations in object- or region-aligned coordinates before pooling. Fixed edges, local contrasts, color bins and texture cues are primitives, not object identities. List where the assumptions break: small objects, unusual viewpoints, clutter, color changes or ambiguous silhouettes.

**A miniature judge-side problem.** Return true iff a red center has a blue pixel directly above it. In a 4×4 symbolic image, translate a positive patch without changing orientation; it should stay true if fully on the board. Swap the center and neighbor colors, or move blue elsewhere while preserving counts; both should fail. At each coordinate combine local red with shifted blue before the global max. This reference implements a spatial relation, not real object recognition. A CNN can express it with local operations; an attention model can express it with a relative head. Compare under a matched op/parameter budget rather than extrapolating from the toy.

**CIFAR scope.** Expose the difference between “a cue is detectable,” “the right class wins inside its group,” and “the right class wins against all 100 classes.” Correct-group oracle 3,665/10,000 versus global 558/10,000 in the first ten-batch Author A experiment makes routing worth investigating; the oracle is not a deployable model and does not tell how much improvement a legal router can get. Score feature bank × readout as separate interventions with equal budgets. Keep same-data trained controls, a declared trained CIFAR-only reference, and externally pretrained systems in separate rows.

**Stop condition.** If the frozen feature map cannot distinguish controlled pairs, don't spend the next sprint adjusting offsets. If local cues do discriminate but the adding-head trace shows older winners being displaced, hold features fixed and test the interface.

# Games and numeric tasks: design by invariants
A good in-game policy starts with a legal-action interface. Annotate the mechanism at the input space level: “move to the ringing thing,” “block an opponent's immediate win,” or “choose the frontier cell connected to the target.” Keep collision, rule legality, and any safety-critical decisions in deterministic game code, not in an approximate learned policy. Score whether a policy suggested an illegal action before the engine mask, so a mask cannot hide a defect.

**Worked boundary.** In tic-tac-toe, a rule inspecting only immediate threats may correctly find every one-move block. It has not solved quiet positions. Freeze a separate quiet suite with no immediate wins for either side; compare to an exact search oracle using a declared horizon and tie order. Report legal-action rate, exact best set hit rate, regret, and latency. A mirror transform should remap the acceptable set; if a row-major tie break is specified, exact move IDs need not be equivariant even when optimal sets are.

**Tabular analog.** For a piecewise-linear response that depends on temperature only above a threshold, a ReLU can implement a hinge. At threshold (T=10), `max(0,T−10)` gives 0, 0, 1 on 9, 10, 11. Test continuity, unit conversion, missingness and interaction crossings. A feature describing global correlation can pass the common region and miss the hinge entirely. Report absolute and squared error plus worst-region behavior, not only one average, and keep any operations fitted from support in a separate lane.

For a numeric-lane pilot, cross shared vs. independent features with raw vs. one frozen score contract. Proposed gates: +5 pp on fresh matched predicate pairs; +1 pp on both image top-1 and routing, or +1 pp acceptable game actions with no illegal suggestions; require positive paired lower bounds and cluster perturbations by base case. These are not observed gains from the language guide. Transfer only when the new domain supplies the equivalent of a role switch, matched distractor, and no-refit circuit intervention.

# Panel decisions and the dissent that mattered
*Six model-generated lenses reviewed the pilot. These are synthetic technical roles, not named people, quotations, or a transcript.*

**Circuit composition.** Trade the action objects between clauses while keeping tokens fixed. Accept the binding explanation only if the named activations trade roles along with the labels. A template near a timing word can mimic a relation without representing it.

**Attention routing.** At the same decision anchor, swap just the routed value vector between a positive and its decoy and run the rest of the frozen graph. Use a same-site sham that restores the original value. Check that the named feature follows the swap but not the sham. A zero-all-attention result can be explained by generic disruption.

**Score interfaces.** Change just the no-fit readout while preserving within-group winners. Measure routing and fine top-1 separately. Weak group evidence, not merely incompatible scores, remains a live rival; the locked CIFAR standardization already failed as a routing fix.

**Dataset controls.** Move beyond reordering familiar clauses. Withhold an entire lexical or syntactic family and pair a true label reversal with an irrelevant-edit control. Blind label adjudication to model arm. Keep the 36-case orbit as a regression suite.

**Compiler and write-out.** Give clean and one-defect twins to the validator. A good diagnostic names the bad reference or token without exposing labels. Then test preflight scaffolding separately, holding the circuit recipe constant. Inspect retry diffs; don't assume the first attempts were truncated.

**Hyper-Skeptic.** The strongest rival is one lucky author draw plus a probe family it happened to cover. One fresh paired win can challenge the narrow story; repeated author blocks are needed to establish a guide effect. A pretrained author may know public rows: exact deduplication is necessary, not sufficient.

**Moderator's decision.** Make the human manual deep enough to debug with. Judge the short model-facing recipe against a length-matched insertion first. Test authoring support and numeric score contracts independently. Do not claim results for tests that haven't run.

# The next experiment: does the guide teach the mechanism?
**Do not combine an updated guide, a new compiler, a new budget and new datasets in one comparison.** First run the same language harness with three prompt treatments: length-matched neutral, v1, and a v2 author brief. Use the same underlying support manifests per dataset, decoder, model/version, token ceilings and 0/1 repair allowance. Freeze randomized run slots before authoring, isolate sessions, and never relay another arm's output or scores. Use a separate randomized test for giving the author the full manual. The full guide is for the researcher; its length is not the hypothesized cause of improvement.

**Check for headroom before freezing.** Use separate development tasks to find where a neutral author fails. Then lock two distinct judge-only challenge families per disputed rule. Two arms on one task are not two tests of a principle. If both arms max out, score the suite as a smoke test rather than a guide-effect trial. Keep n, scope, counterexample and any untested assumptions beside each verdict.

**Judge work before author launch.** Generate new test families rather than recycling the 48 BANK pairs. Lock canonical labels, sample IDs and overlap checks, judge generator and seed/commit, scoring scripts and prediction rules. Pre-classify examples by wording family and structure. Keep a bounded budget sufficient for matched independent writes per arm; start with 12 matched author blocks per dataset; increase only under a rule set before unblinding. Existing official and shadow scores are comparators; touched official sets are not fresh confirmation.

**Suggested locked gates, not yet executed.** Primary: run-level fraction of fresh pairs with both labels right, grouped by family. Practical pilot success: ≥10 percentage-point mean gain versus both controls, with improvement in at least two prespecified held-out families and a positive paired run-level interval; a paired lower interval bound above −1 pp for fresh natural-set mean top-1 and no more than one lost first-pass success per 12-run arm as a delivery guardrail. Include per-dataset results, per-run draws, final-valid and intention-to-test outcomes. Count a noncompletion as zero for the all-run mechanism success rate, not in the conditional top-1 estimate; separately report delivered-valid × conditional accuracy. Cluster family and author-run uncertainty; never bootstrap prompt repetitions as independent test sentences.

**Reversal criterion.** If scoped gains appear only on one reused template, or the best forward pass fails its named isolated ablation, keep the pattern as unverified on new language. If writeout improves without mechanism lift, adopt formatting scaffolding independently and keep testing the design rules.

# A compact author brief
**Current handoff.** Before the six steps below, instruct new authors to test admissible-input recovery. Identify the allowed inputs and retained values. Try a legal decoder first. Show a valid collision if the readings lose the answer, or record what remains open. Justify any added measurement and where it can run. Keep this check internal for artifact-only submissions.

**Historical v2 prompt.** Preserve this block verbatim for replications. Do not change frozen trials or neutral arms. Supply the approved task, support and schema separately. Keep worked solutions and judge probes private.

~~~text
Emit only the declared artifact. Use no fitting, retrieval, code,
pretrained tensors, or data beyond the provided input and support.

1. For the hardest near-neighbor labels, choose what relation changes.
2. Pick its anchor and explicit absence behavior. Define exactly which
   positions and lexical variants you cover. Keep unsupported cases quiet.
3. Combine action, object, and polarity at the anchor before pooling.
   Keep rejected, unknown, and conflicting evidence separate.
4. Put specialists on one score contract. Bound additive weak cues.
   Check the target and strongest rival under joint competition.
5. Privately try a role swap with the same tokens, a clause-order
   reversal, an irrelevant mention, and a no-match boundary case.
   Check a local activation and its effect on the final margin.
6. Reserve time for exact tokenizer spellings, feature references,
   all labels, finite values, and a complete schema-valid writeout.
~~~

**Judge’s record.** Keep the recovery outcome, evidence and scope, author and runtime versions, support and prompt hashes, effort, time and tokens, schema status and retry diffs, compiled hashes, judge manifest, no-fit audit, matched baselines, exact counts, traces and ablations. Archive no private reasoning.

# What to keep, what to test next
**Before release**, record the admissible inputs, target and recovery outcome. Keep the witness or decoder test and identify what is still open. Check scope, unknown versus rejected inputs, interventions and first-pass validity. Compare clean behavior, a nuisance shift and end-to-end cost. The full TREC replay is in Gnomon-iWSP-Benchmarks.md.

**First test to fund:** a fresh language probe with unfamiliar wording families, especially the family the successful circuit missed, crossing intact-clause reversal with a distracting timing word outside the intended attachment. Compare identical weights under original, idealized lexical inputs, and one named feature removal. This is fast and distinguishes at least three routes: coverage, composition, and competition. Keep it judge-only. Then repeat independent author writes under the controlled prompt treatments. Don't move on to 100 classes just to get a bigger number.

**What would change my mind.** If a cheap fixed position rule with enough templates earns the same family-level score as the purported binding circuit, use the simpler rule where it suffices and make the tests harder before claiming generality. If no sign of transfer appears across held-out families or runs, bank the module as a narrow local case, not a broad success. If v2 improves first-pass validity but not mechanism success, keep the compiler-facing section and stop crediting the conceptual guide.

**Source trail.** [Matched pilot and author artifacts record](this preprint package/blob/03bcd256ce8868ed7ea25caf0d394ed1421fa57a/docs/BENCHMARK_LOG_2026-12-10.md); [exact pilot guide v1](this preprint package/blob/61449d0b59461658a8598a69b1b4e03dadb63692/docs/CIRCUIT_ENGINEERING.md); [WSP project experiments](https://csinva.io/weight-space-programming-autoresearch/analyze/toy_examples/report_raw.html); [attention architecture](https://arxiv.org/abs/1706.03762); [calibration and temperature scaling](https://proceedings.mlr.press/v70/guo17a.html). Their experiment protocols are not ours. The score interface here is not a probability calibration claim.

**Bottom line.** A circuit is not interesting just because it fires. It is interesting when we know what makes it fire, what would make it stop, and what it changes in the assembled model.
