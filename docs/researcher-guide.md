# Gnomon researcher guide

**Want to join us in open source research?** Start by checking one claim. A counterexample, a replication, an overlooked citation or a clearer test can each change what we know. You can begin with a pencil. You need no institutional affiliation, paid account or GPU for the exercises here.

[Try a five-minute check](#start-with-one-question) · [Give your agent a task](#work-with-an-agent) · [Choose an experiment](#choose-an-experiment) · [Find compute and grants](research-compute-access.md) · [Research on a small budget](#research-on-a-small-budget) · [Contribute a result](#bring-back-a-result)

## Returning to research? Start with access, not a grant application

You do not need to be employed by a university to start doing useful research. If you are returning after a career break, working independently, teaching, or maintaining an open-source project, choose the smallest test that can answer your question and then find a route that supports it.

**[Explore the research compute access directory →](research-compute-access.md)**  
**Directory last updated: 31 December 2026 · Directory-wide provider terms last checked: 29 December 2026.** Templar's grant call was checked 31 December; see the directory for individual dates.

| What you need | Where to start |
|---|---|
| A GPU or TPU you can run your own code on | [Hardware access](research-compute-access.md#hardware-access) |
| Institutional or national research resources | [Research allocations](research-compute-access.md#research-allocations) |
| Funding for an open-source project | [Open-source and maintainer programs](research-compute-access.md#open-source-and-maintainers) |
| General cloud credits | [Cloud programs](research-compute-access.md#cloud-programs) |
| Model calls, coding assistants, or a public demo | [Hosted inference](research-compute-access.md#hosted-inference) · [Coding tools](research-compute-access.md#research-and-coding-tools) · [Demos and teaching](research-compute-access.md#demos-and-teaching) |

**Match the resource to the experiment.** A grant can cover the wrong service, and a funded account can have zero GPU quota. Check eligibility, covered services, capacity, expiry, payment requirements and publication terms before committing. The directory includes a [sample application](research-compute-access.md#what-to-put-in-a-request) and an [award checklist](research-compute-access.md#before-accepting-an-award). Offers change: read the provider's current terms before applying.

Not ready to apply? Begin with the paper exercise below, or [replay a saved experiment on ordinary hardware](consumer-compute-guide.md). These are real ways to contribute while you build a research record.

## Start with one question

In a hypothetical experiment, a model ranks six people. Its ranking agrees with a fixed reference on **13 of 15 pairs**. Should we be surprised? Try the same question about six materials ranked by strength. Which comparisons share a measurement?

Write down a prediction. A colleague treats the comparisons as 15 independent coin flips. Count the comparisons involving just the first person. If you could shuffle the six ranks instead, which orderings would be at least as favorable as the observation?

<details>
<summary>Check the argument and see what changes at a 1% threshold</summary>

Each person appears in five comparisons. A single change of rank can move several of them. Fifteen independent fair coins give a one-sided probability of `(1 + 15 + 105) / 32768`, about 0.00369, for at least 13 agreements. Those coins allow combinations that no ranking can realize.

Suppose instead that the reference stays fixed and all six-person rankings are equally likely. Count orders with at most two reversed pairs. One has none, five have one and fourteen have two. The tail is `20 / 720`, about 0.02778. The coin calculation would reject at 1%. The ranking test does not. The answer depends on what we assume can be shuffled.

**Where do the fourteen come from?** Label the objects 1 through 6 in reference order. Insert them in that order, starting with 1. Each earlier object placed to the right of the new one adds one reversal. To make two reversals, either move one insertion two places left from the end (four choices, 3 through 6), or move two insertions one place each (choose two of 2 through 6, ten choices). Each final order has one insertion history. Remove the largest label repeatedly to recover it.

Follow the count in [Study 2](https://localsymmetry.github.io/hidden-information-book/study02.html#are-fifteen-pairs-fifteen-trials). As a check, enumerate the orders of four objects first. You should find 1, 3 and 5 orders with zero, one and two reversals.

</details>

That same choice appears in AI research. If you ask one question eight ways, how many independent questions have you tested? In the [first laptop experiment](consumer-compute-guide.md#check-a-claim-on-paper), you can check what happens to individual answers when the total improves.

## Work with an agent

Make your own prediction first. Give the agent a copy of the [research agent brief](research-agent-brief.md) and the public files you want it to use. If your agent has a checkout of this repository, this is enough to get started.

> Read `docs/research-agent-brief.md`. Take the paper route. Use only the named public records. Work out what two accuracy totals force and what they leave open. Give me one check I can repeat, one way the claim could fail and a short private note. You may read the supplied files. Do not run code or send anything outside this conversation.

For a second pass, review the script and explicitly choose the local replay in the brief. Check a pair yourself before accepting an agent’s explanation. Two agents repeating the same source can share the same mistake. Keep responsibility for permission, interpretation and release with a person.

## Choose an experiment

| If you work with… | Start here | Bring back |
|---|---|---|
| Probability or experimental design | [Study 2](https://localsymmetry.github.io/hidden-information-book/study02.html) and the [three-specimen example](consumer-compute-guide.md#design-a-small-study) | A split that tests new specimens, with a counterexample to a leaking split |
| Linear algebra or sensors | [Study 1](https://localsymmetry.github.io/hidden-information-book/study01.html#sensors-with-different-fields-of-view) and [Chapter 6](https://localsymmetry.github.io/hidden-information-book/ch06.html) | An allocation of five sensors and the direction that remains poorly measured |
| Numerical methods | [Reorder two networks](https://localsymmetry.github.io/hidden-information-book/labs/composition.html) and [Study 8](https://localsymmetry.github.io/hidden-information-book/study08.html#same-blocks-different-order) | Two orders with the same clean output and a disturbance that separates them |
| Model evaluation | [Try the paired-view lab](paired-view-lab.html) and [replay its data](consumer-compute-guide.md#replay-the-decisions) | One pair where a correct answer is lost, the view numbers and both choices |
| Transformer internals | [Study 13](https://localsymmetry.github.io/hidden-information-book/study13.html), [Study 14](https://localsymmetry.github.io/hidden-information-book/study14.html#the-control-that-won) and the [four-pass study](../results/loop-composition/README.md) | A comparison that separates a change in probability from a change of winner |

On GitHub, use **Download raw file** on the HTML lab and open the saved file in a browser. It works offline with JavaScript. For a paper exercise, [start here](consumer-compute-guide.md#check-a-claim-on-paper).

### How many answers could a better choice recover?

Suppose two models answer the same 4,096 questions. The first gets 952 right. The second gets 916 right, including 50 that the first missed. If you knew the answer key, could you get **1,010** right just by choosing between their answers?

The numbers come from a Gnomon experiment on Muse Glimmer 1.5 30B. We wanted a model to give a spreadsheet cell the right integer while changing its responses to writing requests as little as possible. **U** was the ordinary training control, a rank-four [LoRA](https://arxiv.org/abs/2106.09685) on the feed-forward output matrix in block 20, counting from zero. To build **P** we adjusted U’s input factor to preserve its linear action on 20 arithmetic examples and suppress it on 16 writing examples. We used activations from the last prompt position. The adapter still acts at every position. **C** compressed P into a 98,560-byte attachment.

| Setting | Official Q4_K hits | Writing drift | Gnomon KL hits | Writing drift |
|---|---:|---:|---:|---:|
| Original | 93 | 0 | 86 | 0 |
| U | 952 | 0.586235 | 802 | 0.748572 |
| P | 927 | 0.292962 | 801 | 0.491777 |
| C | 916 | 0.293243 | 797 | 0.492999 |

We drew 4,096 problems from 20 templates. The entire answer had to be the canonical integer and stop within 16 token decisions. Even U missed over three quarters. Writing drift estimates the mean total variation distance from each original model’s distribution of openings. We sampled one opening per request on 2,048 other requests, stopping at an end token or eight decisions. Both models saw the same questions and requests. We did not grade prose quality.

<details>
<summary>Check the ceiling and see what protection cost</summary>

On official Q4_K, switching from U to C repaired 50 answers and spoiled 86. Keep every U success and add the 50 repairs. The ceiling is **1,002**. You can check from the other side with 916 + 86. On KL, C repaired 66 and spoiled 71, giving **868**. A new intervention might supply a third answer.

C cut estimated writing drift relative to U by about 50% on official and 34% on KL. P and C each passed a joint test against U on both models after Holm correction across twelve claims. We required evidence of improvement over the original, an observed improvement of at least three percentage points, less than two points of **net** loss against U and more than 10% lower drift. On official, 86 lost answers alone exceed two points. The 50 gains matter.

These are aggregate results from a private study. You can check the arithmetic here. Repeating the model runs would require the underlying files.

</details>

<details>
<summary>Try writing a rule in weights</summary>

Here is a small [weight-space programming (WSP)](../preprints/weight-space-programming-and-iwsp/guides/GNOMON_WSP_FIELD_GUIDE.md) exercise. Can a linear map give these outputs?

| Input (x, y, z) | Required output |
|---|---:|
| (1, 0, 0) | 2 |
| (0, 1, 0) | 1 |
| (1, 0, 1) | 0 |
| (0, 1, 1) | 0 |

Subtract row two from row one and row four from row three. The same input difference would need two outputs, 1 and 0. A single nonlinear unit `max(0, 2x + y − 2z)` works on all four rows.

Now keep only `a = 2x + y − z`. Rows two and three both report 1 but demand different answers. With only a and identical available history, no rule can guarantee both. One extra bit, z, lets `(1 − z)a` work on the four rows. The [iWSP recovery check](../preprints/weight-space-programming-and-iwsp/README.md#core-principles) asks which distinctions survive. We built this little circuit by hand. We fitted U from examples.

Change the requirement. Demand linearity on all signed combinations of the first two rows, and separately on all signed combinations of the last two. The shared input `(1, −1, 0)` now requires both 1 and 0. Even a nonlinear map outside those spans cannot satisfy both demands.

</details>

<details>
<summary>Can two changes that tie at 51 out of 64 help each other?</summary>

In a separate experiment on Loop-29 without U, four different digits repeat. Which digit appears at position n? Before seeing either layout of the digits, a fitted reader predicted the slot `(n − 1) mod 4` correctly on all 32 questions. We tried two layouts per question.

We doubled a query offset at semantic block 43, counting from zero. Applying the final readout there put the right digit ahead of the other nine on all 64 layouts. A non-digit won all 64 over the full vocabulary. We then changed only the last prompt position and reran the remaining layers. Semantic blocks 47 and 48 are physical blocks 48 and 49 in Loop.

| After the doubled offset | Right among digits /64 | Right over all tokens /64 | Both layouts right over all tokens /32 |
|---|---:|---:|---:|
| Continue normally | 41 | 27 | 7 |
| Redirect two heads at 47 | 61 | 51 | 22 |
| Skip attention at 47 and both updates at 48 | 55 | 51 | 20 |

For redirection we supplied the four digit positions. In each of heads 20 and 5 we moved the entire attention mass on those positions to the predicted slot. On ten of the thirteen misses, the right digit still led among digits but the word `The` won. We scored the first token only. The heads and the best of 16 skip patterns were selected on this panel. Replacing the position number with the predicted slot before inference already gave **61 unrestricted hits**.

Each of the actions scoring 51 got five layouts right that the other missed. With the key, choosing per layout reaches **56**. One question needs opposite choices across layouts. Requiring one action per question leaves **55**. Now suppose a rule sees only the predicted slot. For each slot it must choose one action for all eight questions.

| Slot | Redirect hits | Skip hits | Redirect complete pairs | Skip complete pairs |
|---|---:|---:|---:|---:|
| 0 | 10 | 12 | 4 | 4 |
| 1 | 14 | 14 | 6 | 6 |
| 2 | 13 | 11 | 6 | 4 |
| 3 | 14 | 14 | 6 | 6 |

Take the larger hit count at each slot and add. The best of the 16 possible rules gives **53**. For complete pairs, we counted 24 questions where the two actions together cover both layouts. One requires opposite choices. Optimizing this score under the three rules gives **24, 23 and 22** out of 32. Each is a retrospective upper bound. We have yet to show a learner can find a good rule without the key.

</details>

**Bring back a test.** Pick the information a selector may use, then freeze the rule before trying fresh questions. Compare with each fixed action, number replacement and a deliberately shifted slot. For an adaptive rule, score both layouts before updating. Compare against the frozen starting rule. Report unrestricted first choices, complete answers, losses and effects on unrelated requests. [Study 14](https://localsymmetry.github.io/hidden-information-book/study14.html) explains why a lead among digits can be misleading.

### Find the guides and research

- **[Hidden Information · Research companion](https://localsymmetry.github.io/hidden-information-book/companion.html)** is the research compendium. Its **14 studies** connect proofs, assumptions and experimental controls to the [21 chapters](https://localsymmetry.github.io/hidden-information-book/). Check the [experiments](https://localsymmetry.github.io/hidden-information-book/records.html), [failed predictions](https://localsymmetry.github.io/hidden-information-book/negative-results.html) and [scope of formal verification](https://localsymmetry.github.io/hidden-information-book/theorems.html#what-lean-checks).
- **[Research log](../RESEARCH_LOG.md)** follows an experiment from a question to the recorded evidence. **[The Elements of Gnomon](../ELEMENTS_OF_GNOMON.md)** maps the wider research program. The [prior-art charter](../NOVELTY_AND_PRIOR_ART.md) explains how we separate earlier work from a proposed contribution.
- **[Preprints](../README.md#research-preprints)** include [nonlinear probes](../preprints/nonlinear-kernels/README.md) and [attention memory](../preprints/gauge-calibrated-kv-compaction/README.md). Read the stated status. Compare the claim with its assumptions, the tested inputs and the limits of the evidence. A proof of a mathematical model does not establish performance on a new dataset.

## Research on a small budget

**Start with [AI research on ordinary hardware](consumer-compute-guide.md).** Here are four questions you can answer without renting a machine.

| Question | Cheapest check | Limit |
|---|---|---|
| Did a proposed method beat both baselines? | [Subtract the published totals](consumer-compute-guide.md#check-a-claim-on-paper). | Totals leave individual changes unresolved. |
| Does a sign convention matter? | [Remove one alignment step](consumer-compute-guide.md#change-one-assumption) in a CPU replay of saved probabilities. | The model has already run. This changes the scoring rule. |
| Can I skip an expensive evaluation? | [Inspect the selection example](../results/loop-composition/instrument/selection.py) and try the bounds below. | A decision needs valid bounds in the same units. |
| How fast did a 30B model run on a consumer Colab allocation? | [Audit the L4 pilot](consumer-compute-guide.md#what-happened-on-an-l4). Look for the missing output before dividing tokens by time. | A successful exit left throughput unknown. |

<details>
<summary>Can you certify a winner after two evaluations?</summary>

**On paper, use only these three facts.** You want the smallest loss. Option 1 cannot score below 7. Option 2 achieves 5. Option 3 cannot score below 8. Which evaluation can you skip?

You can skip option 3. Its lower bound already exceeds 5. Now suppose the **only** lower bound for option 3 is 5. Losses of 7, 5 and 5 satisfy all three facts. You cannot certify a unique winner.

**Now inspect the linked code.** In its example the first evaluation supplies a lower bound of 6 for option 3 (the last entry in `[7, 3, 6]`). The second improves it to 8. If you change just that 8 to 5, the earlier 6 still rules out a tie. The routine uses the current leader's bounds to decide whether to stop, so it asks for a third evaluation anyway. Could you save that call by retaining the strongest valid bound for each option? Count evaluations separately from elapsed time.

</details>

If the question needs new measurements, [estimate memory and cost](consumer-compute-guide.md#size-and-cost-the-job) and [test whether to proceed](consumer-compute-guide.md#decide-whether-to-run). The [compute directory](research-compute-access.md) covers [open-source support](research-compute-access.md#open-source-and-maintainers), [hardware](research-compute-access.md#hardware-access), [research allocations](research-compute-access.md#research-allocations), [cloud programs](research-compute-access.md#cloud-programs) and a [sample application](research-compute-access.md#what-to-put-in-a-request). Verify permission, quota, all charges and shutdown before any launch.

## Bring back a result

1. **Keep a [research note](consumer-compute-guide.md#write-a-research-note).** Give the exact claim, source and revision, prediction, comparator, evidence, failure cases and a next check. State which steps you and any agents actually performed.
2. **[Review what may be shared](consumer-compute-guide.md#decide-what-to-share).** Check each file’s license, data permissions, privacy and potential misuse. A public repository can contain material with different terms. Use an invented example when the real input must stay private.
3. **[Offer a small contribution](../CONTRIBUTING.md).** Check for an existing discussion first. For a public correction, explain which sentence changes and include a check the next reader can repeat. Keep uncertain or sensitive material with the authorized reviewer.

A useful first note might say, “I counted six ranked objects, each present in five pairs. Shuffling the six ranks changes the decision at 1%. Before extending this result, I would check whether those ranks are exchangeable.” That is enough for the next person to test.
