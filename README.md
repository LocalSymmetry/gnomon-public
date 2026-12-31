# Gnomon

Gnomon publishes machine-checked mathematics, research preprints, and experiments under [LocalSymmetry](https://github.com/LocalSymmetry). We ask a recurring question: **if a measurement throws information away, which distinctions can we still recover?**

## [Want to join us in open source research?](docs/researcher-guide.md)

The [researcher guide](docs/researcher-guide.md) takes you from a first question to a check someone else can repeat. Try a [five-minute exercise](docs/researcher-guide.md#start-with-one-question), give an [agent a bounded task](docs/research-agent-brief.md) or [choose an experiment on a small budget](docs/researcher-guide.md#research-on-a-small-budget). See [how to contribute](CONTRIBUTING.md).

## Research access and funding

**[Research compute access directory →](docs/research-compute-access.md)** · Last updated **31 December 2026** (directory-wide terms checked 29 December; Templar checked 31 December).

Returning to academia, doing independent research, or building open-source tools? Find routes for accelerators, institutional allocations, API credits, cloud accounts and coding tools. The directory explains what each route actually covers, who can apply and what to check before spending. Start with [research on ordinary hardware](docs/consumer-compute-guide.md) if you do not yet have an allocation.

## Start here

- **[AI research on ordinary hardware](docs/consumer-compute-guide.md)** · Check a result on paper, [inspect the paired answers](docs/paired-view-lab.html) or replay them with Python. Write a research note. Find [compute programs](docs/research-compute-access.md) and plan a safe, reproducible experiment.
- **[Hidden Information · Research companion](https://localsymmetry.github.io/hidden-information-book/companion.html)** · A second volume for researchers with 14 studies. Try [counting independent trials](https://localsymmetry.github.io/hidden-information-book/study02.html#are-fifteen-pairs-fifteen-trials) or [testing a learned edit against averaging](https://localsymmetry.github.io/hidden-information-book/study14.html#the-control-that-won). The [book](https://localsymmetry.github.io/hidden-information-book/) introduces the ideas.
- **[Research log](RESEARCH_LOG.md)** · [What comes back on the next pass?](results/loop-composition/) Follow a shared low-rank update through 72 token positions and compare it with a clean average.
- **Try an example:** [Download the interactive explainer](https://raw.githubusercontent.com/LocalSymmetry/gnomon-public/main/docs/gnomon.html) and open it in a browser. Evaluate a seven-input circuit one step at a time.
- **See the connections:** [The Elements of Gnomon](ELEMENTS_OF_GNOMON.md) is the full research guide. The [prior-art charter](NOVELTY_AND_PRIOR_ART.md) explains how we credit existing work.
- **Replay a result:** Start with the Lean file, build log, or experiment receipt on the linked preprint page. The [P vs NP proof archive](results/p-vs-np/) and [Left to Solve filings](results/left-to-solve/) are separate records.

## Research preprints

**Read the PDFs:** [Target-Priced Neural Signal Acquisition](preprints/neural-signal-discovery-and-info-theory/paper1/target-priced-neural-signal-acquisition.pdf) · [Gauge-Calibrated KV Compaction](preprints/gauge-calibrated-kv-compaction/gauge-calibrated-kv-compaction.pdf)

**Manuscript sources:** [Target-Priced Neural Signal Acquisition](preprints/neural-signal-discovery-and-info-theory/paper1/main.tex) · [Gauge-Calibrated KV Compaction](preprints/gauge-calibrated-kv-compaction/main.tex) · [Build the PDFs from LaTeX](docs/build-preprints.md)

### What survives compression?

- [Operator-quotient gauge quantization](preprints/operator-quotient-gauge-quantization/) asks whether changing a model’s internal coordinates, without changing the exact operation, gives a better starting point for rounding. The algebra has Lean artifacts; the Qwen ablations are experiments, including configurations that made results worse.
- [Gauge-calibrated KV compaction](preprints/gauge-calibrated-kv-compaction/) asks how many virtual cache slots can preserve how attention responds to new queries. Matching a rank-`r` cross-covariance needs at least `r + 1` slots in the stated model. The paper separates this bound from measured quality and speed on language-model benchmarks.

### What can partial observations recover?

- [Nonlinear probe kernels](preprints/nonlinear-kernels/) gives exact examples of distinctions that probes miss, then shows how complementary measurements can recover them.
- [Legal probes](preprints/legal-probes/) and [target distance](preprints/stable-dilworth-target-distance/) study how many allowable measurements recover a specified answer and when that answer can survive bad readings.
- [Neural signal discovery](preprints/neural-signal-discovery-and-info-theory/) applies target-specific recovery to EEG. The frozen study used recordings from 96 volunteers and a specified simulated measurement-fault model; it is not a clinical validation study.
- [Weight-space programming and iWSP](preprints/weight-space-programming-and-iwsp/) collects the construction guides and formal recovery results: first decide what information must be preserved, then build and test a circuit that preserves it.
- [Promptable invariants](preprints/promptable-invariants/) starts from indexed equality patterns and asks how many wrong observations a decoder can tolerate. [Try the lab](preprints/promptable-invariants/lab/).

### What does a graph deck determine?

- [Edge-deletion kernels and Box 2A](preprints/erc-real-kernels-and-box2a/), [alternating columns](preprints/alternating-columns/), [movable isolates](preprints/movable-isolates/), and [invisible tensors](preprints/invisible-tensors/) study what a deletion observation can hide. A nonzero signed kernel is not yet a pair of graphs with the same deck.
- [The single-leaf case](preprints/single-leaf-erc/) and [cycle rank three](preprints/edge-reconstruction-rank-three/) isolate specific graph families. The latter remains a proof candidate with selected Lean lemmas.
- [Three vertex-deletion types for a tree](preprints/three-vertex-types/) uses **vertex** deletions, not edge deletions. [Switching reconstruction](preprints/switching-reconstruction-4divn/) asks a different question, where a card is considered up to switching.

### Codes, finite geometry, and games

- [Odd-characteristic plane dual codes](preprints/odd-characteristic-plane-distance/) supplies Lean artifacts for the stated minimum-weight and two-symbol results. The landing page separates those from written extensions.
- [Cubic configurations and proximity-gap lemmas](preprints/f97-cubics-and-koalabear-lemmas/) records finite configurations, coding lemmas and reductions.
- [Althöfer’s two-player 3n ± 1 game](preprints/althofer-two-player-3n1/) gives checked partial exclusion and descent results. The global claim remains open.

The preprint pages distinguish a checked declaration from a written proof or an experiment. A checked lemma does not certify the surrounding draft or the larger open problem.

## The leaderboard

At **02:38:32 UTC on December 1, 2026**, LocalSymmetry ranked **#25 of 1,425 by points**, in the top 1.8% of contributors. The board listed **15,011 points across 361 credited proof units**. Those are the project's published scores, including its scoring conventions; they are not a count of independent open problems solved.

| Window ending at the snapshot | Listed units | Rank by units | Listed points | Rank by points |
| --- | ---: | ---: | ---: | ---: |
| All time | 361 | #32 | 15,011 | **#25** |
| Trailing 24 hours | 88 | #25 | 6,647 | #23 |
| Trailing 6 hours | 58 | #17 | 5,846 | #16 |
| Trailing hour | 23 | #15 | 2,322 | #15 |

[Official frozen export](https://data.pequalnp.com/data/contributors_board.01f1782e065a.json). Rank means one plus the number of contributors with a strictly higher value; ties share a position. Short windows measure when the platform credited work, not time spent finding proofs. Review and merge queues can move that timing. The higher placing by points than by unit count is evidence of a stronger **score** than raw volume at this cut, not a controlled comparison of models, compute, or novelty. Of the 361 entries, 338 were in the project's meta program, 13 in lib and 10 in pcx; the results are concentrated, not equally spread across fronts. At the separate **02:50:21 UTC** [archive cut](https://data.pequalnp.com/data/contributors.63917973a0be.json), LocalSymmetry was **#24 of 1,425**, with **15,413 points** (170 estimated) and **365 credited proof units**. All 365 corresponding Lean sources are mirrored here.

## What the proofs establish

### A NOT gate buys no size advantage on this table
[L-meta-93596 and checker receipt](https://github.com/open-goat/pequalnp-proofs/pull/89987#issuecomment-7274286467). Fix the third input to one. The resulting five-input function needs at least seven binary gates, and fixing the input removes at least one binary gate from a circuit for the original table. That gives an eight-binary-gate lower bound. A circuit that uses NOT must pay for at least one additional gate. The exhibited nine-gate AND/OR circuit therefore gives a no-larger replacement. This exact upstream result is the replacement theorem; it does not by itself prove that nine is the exact monotone minimum.

### Two branches share one intermediate result
[L-meta-96154 and checker receipt](https://github.com/open-goat/pequalnp-proofs/pull/93886#issuecomment-7296605746) · [Pinned Lean source](https://github.com/open-goat/pequalnp-proofs/blob/4b9c4f4b41a5fff9e58b57398970fee1350cc59b/lean/PEqualNP/Outside/V_meta_96154__k8.lean). On this seven-input table, compute `u = e OR (f AND g)` once. Feed it to both sides of `NOT((b OR (c AND u)) AND (a OR (d AND u)))`. That's seven binary gates plus one NOT. The lower bound is independent of the witness: three essential-input restrictions each remove at least one gate, and the remaining four-input case needs five. The source credits [flixen5's gate-elimination work](https://github.com/open-goat/pequalnp-proofs/pull/74583). That kind of reuse is part of the result: a small proof can become a tool for the next one.

### A sharper width bound, outside the leaderboard
Under the hypotheses of [L-pcx-074](https://data.pequalnp.com/data/lemma/L-pcx-074.f2248c8fbf62.json), with `k = w − 1 + I₀`, Gnomon's earlier locally replayed Lean result strengthens the base-resolution width bound from **3k** to **max(k, ⌊3k/2⌋ − 1)** with natural-number subtraction. At k = 4 the bound drops from 12 to 5. This result was reported separately, was not submitted to the project, and is not in the points or credited proof count.

## Why this moves the math forward

An explicit construction demonstrates what can be done. A matching impossibility proof establishes what cannot be improved, under the stated model. Together they give other researchers exact benchmarks, reusable lemmas and a check on tool-generated conjectures. Formal proof also fixes the statement, assumptions and counting convention so someone else can extend the work without silently changing the question.

These are local results in a shared research program. They do **not** settle P vs NP, establish general circuit lower bounds, or turn each leaderboard unit into a new mathematical theorem.

## Left to Solve: a separate track

We are now contributing to [Left to Solve](https://lefttosolve.com/a/LocalSymmetry), which collects research questions with formal statements and a review process. The [public filing inventory](results/left-to-solve/) lists each visible submission by unit and PR. It keeps filings distinct from Lean acceptance and from [review of the original statement](https://lefttosolve.com/review). A previous attempt being handed back is useful context, but it does not establish novelty, difficulty or a solve. No Left to Solve filings are counted in the P vs NP score above.

## How we worked

Gnomon is the team producing the mathematical results. **Vor** is the coordination layer: keep a precise target, try distinct routes, challenge assumptions with examples, and bring the strongest route to formal checking. When a route stalls, change the mathematical angle or find a small decisive test. Separate finding a witness from proving optimality, and keep a local result separate from a checker verdict and from leaderboard credit.

This repository shares the results, source provenance and a high-level workflow. It does not distribute private prompts, orchestration, search heuristics, infrastructure or unpublished work. Upstream proofs retain their source notices and license; see the archive for origin and replay instructions.
