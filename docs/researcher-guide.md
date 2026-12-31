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
