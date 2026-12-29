# AI research on ordinary hardware

<a id="consumer-grade-research-compute-a-gnomon-field-guide"></a>

*A Gnomon field guide for mathematicians and other STEM researchers*

**[Want to join us in open source research?](researcher-guide.md)** The [researcher guide](researcher-guide.md) has starting questions and a [brief for your agent](research-agent-brief.md).

A new method gets **19 more answers right**. How many previously correct answers did it spoil?

You can put bounds on the answer with a pencil. With a laptop, you can find the exact count in a published experiment. Along the way you will choose a fair comparison, test an assumption and write a result someone else can check. **You can do this without an account, a model download, a graphics processor (GPU) or a paid service.**

**For researchers** · *[Hidden Information](https://localsymmetry.github.io/hidden-information-book/)* has a second volume, the **[Research companion](https://localsymmetry.github.io/hidden-information-book/companion.html)**. Its 14 studies form a compendium of proofs, experiments and research questions. [Choose a study by question](#explore-the-research-companion) or try the puzzle first.

| Start with | First task | What you can contribute |
|---|---|---|
| This page and a pencil | [Check a claim on paper](#check-a-claim-on-paper) | A counterexample to an overstatement and a sharp bound |
| A browser | [Try the interactive exercise](#try-the-interactive-exercise) | An example of the difference between a possible result and an observed one |
| Python 3.10 or newer | [Replay the decisions](#replay-the-decisions) | Paired counts and a test of what an average can hide |
| A question from your field | [Design a small study](#design-a-small-study) | A test that distinguishes two explanations |
| A need for compute | [Find an access program](research-compute-access.md) | A shortlist based on your experiment, affiliation and spending limits |
| A possible GPU allocation | [Decide whether to run](#decide-whether-to-run) | A costed plan or a documented reason to stop, without starting a machine |

**Before you start**, use only the public numbers or supplied examples here. If you bring your own data, [check permission and potential harm](#decide-what-to-share) before copying a single row to a new place. You can finish with a private note.

<a id="a-30-minute-route-into-the-work"></a>

**A first half hour.** Try five minutes for a prediction, fifteen for one check and ten for a [research note](#write-a-research-note). Stop there if you like. The compute sections are a reference for projects that need new measurements.

[Responsible use and release](#decide-what-to-share) · [Memory and cost](#size-and-cost-the-job) · [Compute providers](#where-to-find-compute) · [Research grants](#research-compute-support) · [Run and recover](#run-and-recover-a-bounded-job) · [What happened on an L4](#what-happened-on-an-l4) · [Final checklist](#final-checklist)

<a id="1-start-with-the-experiment-not-the-accelerator"></a>

## Check a claim on paper

**Question.** Did a method called *Switch* get more answers right than **both** comparison methods? A comparison method is a *baseline*. Before reading the scores, write the rule you will use. Here, a tie or a loss against either baseline defeats the claim. If the methods were scored on different questions, the comparison is inconclusive.

Gnomon's [four-pass study](https://github.com/LocalSymmetry/gnomon-public/tree/530d33b743366d6c5b55cedd48b8ab77a4e78933/results/loop-composition#a-strong-last-pass-control) used the language model [Ouro-1.4B](https://huggingface.co/ByteDance/Ouro-1.4B/tree/574fa66cb8bf5abdc979642d01cf2b79b16bfab1). Put 33 beside A and 20 beside B. Ask which is larger. Swap the numbers, ask which is smaller, or do both. Repeat with B printed first. These eight versions, called *views*, test one underlying number pair. The model makes four passes through the same stack of layers. At the answer position it gives each possible next piece of text, called a *token*, a probability. Here we compare only the tokens for A and B, even if another token is more likely than either.

| Method | What it does | Correct on the same 512 views |
|---|---|---:|
| Last only | Combines two predictions, with and without a small edit on the last pass | 434 |
| Switch | Uses an alternative that edits earlier passes too if it passes a loss test for the whole pair. Otherwise keeps Last only | 453 |
| Aligned average | Uses the unedited model, puts all eight views in the same orientation and averages their scores | 512 |

**Verdict.** Switch gained 19 over Last only and lost 59 to the aligned average. The claim fails. The comparison is about A/B choices on **64 pairs**, each seen eight ways. Switch and the aligned average both use information across views of a pair. Switch needs both candidate paths. The loss test checks penalties for assigning too little probability to a correct answer. Its aim differs from counting correct answers. Neither result tells us how well a single new prompt will work or which method costs less. An ordinary numerical comparison already solves the arithmetic. The scientific question concerns the model's behavior when the presentation changes.

### How much could the total hide?

Call a wrong-to-right change a *fix* and a right-to-wrong change a *regression*. Let their counts be `F` and `H`. Answers that stay right or stay wrong cancel when we subtract totals. So `F − H = 453 − 434 = 19`.

At most 59 answers can regress because Switch misses only 59. These two hypothetical arrangements fit **exactly the same published totals**.

| Possible pairing | Both right | Fixes | Regressions | Both wrong |
|---|---:|---:|---:|---:|
| No regressions | 434 | 19 | 0 | 59 |
| Most regressions | 375 | 78 | 59 | 0 |

For the second row, check `375 + 59 = 434` and `375 + 78 = 453`. Each row sums to 512. This proves the bounds are sharp **given only the two totals**. The recorded decisions will tell us where the experiment falls. **Pause here** and write down what the totals establish before you look at the rows.

**Try the general case.** For `N` matched binary outcomes with integer old and new correct counts `0 ≤ A, B ≤ N`, show that `max(0, A − B) ≤ H ≤ min(A, N − B)`. Every regression consumes an old success and a new error. To see sufficiency, fill the four cells in the order above with `A − H`, `B − A + H`, `H` and `N − B − H`. All four are nonnegative integers exactly for integer `H` in that range.

**A paper-only note you could keep.** “I checked the main row of Gnomon's four-pass study at `530d33b`. Switch beats Last only by 19 views but trails the aligned average by 59. The totals permit 0–59 regressions against Last only. I checked arithmetic, without rerunning the model. Next I would pair the recorded predictions.” If the two methods did not score exactly the same views, stop. Equal denominators alone cannot establish a paired comparison.

**A second test.** Change just the baseline to the aligned average. It got every view right. Now the totals alone force exactly 59 regressions for Switch. The comparator is part of the claim.

### Try the interactive exercise

Open the [paired-view lab](paired-view-lab.html). On GitHub, select **Download raw file** and open the saved HTML in a browser with JavaScript enabled. All observations are inside. No data are sent. The paper and Python routes work without it.

Try 5 regressions, then 59. Check that the totals stay at 434 and 453. Now reveal the main comparison. Inspect a pair, then use the fitting example to find a correct answer that averaging turned into an error. Write down the pair, the affected views and one thing the replay cannot tell you. The [Python route](#replay-the-decisions) shows how to recover the same records from the source files.

<a id="researcher-compendium"></a>

## Explore the Research companion

*Hidden Information* has two ways in. The [21 chapters](https://localsymmetry.github.io/hidden-information-book/) introduce the ideas through examples. The **[Research companion · 14 studies](https://localsymmetry.github.io/hidden-information-book/companion.html)** takes a question from the book and follows it into a proof or a controlled experiment. You can start at any of its four parts. Choose one row and try the check before reading the argument.

| Your starting point | Open the study | A first check |
|---|---|---|
| Linear algebra and measurement | [1 · How many noisy sensors are enough?](https://localsymmetry.github.io/hidden-information-book/study01.html#sensors-with-different-fields-of-view) | Each sensor sees either coordinates 1 and 2 or coordinates 2 and 3. Split five sensors between the two families. Which outer coordinate can at most two sensors see? Why might that matter for mean squared error? |
| Statistics and experimental design | [2 · Are fifteen pairs fifteen trials?](https://localsymmetry.github.io/hidden-information-book/study02.html#are-fifteen-pairs-fifteen-trials) | Rank six people. Of the 15 pairwise comparisons, how many involve the first person? Decide what to permute. |
| Numerical analysis and networks | [8 · Can changing the order amplify noise?](https://localsymmetry.github.io/hidden-information-book/study08.html#same-blocks-different-order) | Take two operations that cancel on a clean input. Insert one disturbance between them. Reverse the order and track the error. |
| AI experiments | [13 · What survives a reset?](https://localsymmetry.github.io/hidden-information-book/study13.html) and [14 · Which control wins?](https://localsymmetry.github.io/hidden-information-book/study14.html#the-control-that-won) | Follow the four passes in the paper puzzle. Which intervention changes a probability? Which changes the winning letter? |

**From the book to a first result.** In the [interactive experiment](https://localsymmetry.github.io/hidden-information-book/labs/loop-returns.html#switchTest), pick a number pair and inspect the test for replacing the last pass. The [replay below](#replay-the-decisions) checks which letters actually changed. These are two different questions about the same records.

**From a study to a contribution.** Choose one assumption. Write the smallest example in which it could fail and compare your prediction with the [run records](https://localsymmetry.github.io/hidden-information-book/records.html) or the [theorem and proof index](https://localsymmetry.github.io/hidden-information-book/theorems.html#what-lean-checks). Check [failed predictions](https://localsymmetry.github.io/hidden-information-book/negative-results.html) before proposing an explanation. Record what you checked and what remains open in a [research note](#write-a-research-note).

[Browse all 14 studies](https://localsymmetry.github.io/hidden-information-book/companion.html) · [Read the companion as one manuscript](https://github.com/LocalSymmetry/hidden-information-book/blob/main/book/RESEARCH_COMPANION.md)

<a id="a-contribution-that-needs-no-gpu"></a>

## Replay the decisions

If you started here, [read the three methods](#check-a-claim-on-paper) first. A group is one number pair. A view is one way of presenting it. We will count wrong-to-right changes (fixes) and right-to-wrong changes (regressions).

1. **Were any of the 19 extra correct answers bought at the expense of other answers?** Count fixes and regressions between Last only and Switch. A single regression rules out “no trade-off.”
2. **Does averaging raise the total without spoiling any right answers?** Keep the unedited model's recorded probabilities fixed. Change only the decision rule, from scoring each view separately (*Single*) to using the aligned average (*Average*). Try the prediction that averaging improves the total without spoiling a single correct answer. Test both parts on the fitting set, where one counterexample suffices to rule out universal improvement. Write down your own prediction before running the code.

### Run it locally

1. Use the repository containing this guide. On GitHub open the [repository](https://github.com/LocalSymmetry/gnomon-public), select the revision containing this guide and its script and choose **Code → Download ZIP**. The older study revision `530d33b` identifies the data only. Extract it. If you already have a checkout, use that. Record the revision from the page's permanent link or `git rev-parse HEAD` in a Git checkout.
2. Open the extracted folder in a terminal. The right folder contains `README.md`, `docs` and `results`. Read [the audit script](paired_view_audit.py) first. It reads two local data files, writes its report to the terminal and uses only the Python standard library. It makes no network requests.
3. Check `python3 --version`. Use a maintained version of [Python](https://www.python.org/downloads/). The script requires at least 3.10. On Windows, use `py -3` in place of `python3` if you have the Python launcher. Run each command separately.

~~~sh
python3 -I docs/paired_view_audit.py
python3 -I docs/paired_view_audit.py --split fit
~~~

`-I` runs Python in isolated mode. It reduces interference from local packages. It does **not** make untrusted code safe. The script checks the two input files against the [published checksums](https://github.com/LocalSymmetry/gnomon-public/blob/530d33b743366d6c5b55cedd48b8ab77a4e78933/results/loop-composition/SHA256SUMS) before parsing them. A checksum detects different bytes. It says nothing about whether the measurements were collected correctly.

### Check your output

~~~text
main: 64 groups, 512 views
last -> switch: 434 -> 453, 19 fixes, 0 regressions, 16 groups changed
  Both correct: 434. Both wrong: 59.
single -> average: 297 -> 512, 215 fixes, 0 regressions, 64 groups changed
  Both correct: 297. Both wrong: 0.
~~~

The first line of comparison resolves the paper puzzle. The 19 fixes occurred in **16 pairs**. This counts groups with a changed answer. Switch chose the alternative **method** for 43 groups. In 27 of them, no preferred letter changed. Check `10,16` in the main `--rows` output. The `use_loop` flag is true for the entire pair, yet both methods give `BAABAAAB` in view order.

On the fitting set, used for development, look for these lines.

~~~text
single -> average: 68 -> 124, 58 fixes, 2 regressions, 32 groups changed
  Both correct: 66. Both wrong: 2.
  Regression: 37 vs 35, view 1
  Regression: 37 vs 35, view 4
~~~

**Follow one failure.** Run `python3 -I docs/paired_view_audit.py --split fit --rows` to print the paired records as CSV. Find `37,35`. On views 1 and 4, the answer key and Single both say A. Average says B. On views 2 and 3 both rules are wrong. One pair accounts for both regressions. That single example rules out the prediction that no correct answer would be lost.

**If your result differs**, keep the first error, command, version and revision. A missing file usually means the wrong folder or an incomplete extraction. If Python rejects `strict=True`, check its version. For a checksum mismatch, get the matching files from the pinned [study snapshot](https://github.com/LocalSymmetry/gnomon-public/tree/530d33b743366d6c5b55cedd48b8ab77a4e78933/results/loop-composition). Keep the directory structure. Do not change a checksum to force a pass. If inputs match, compare the first differing pair and view. Record an unexplained discrepancy as unresolved.

**A good stopping point.** You have checked a real comparison and found a case where an improved total hides a failure. [Write it up](#write-a-research-note) or try changing one assumption below.

### How the average works

`instrument/views.json.gz` contains the recorded midpoint probabilities of A and B. `results/chord_score.json` contains fitted mixture weights and decisions. Both paths are inside `results/loop-composition`. The script joins by number pair within each split, checks the expected group and view counts, and uses the archive's fixed view order. For each letter, the script combines the two endpoint probabilities with a saved weight `w` as `(1 − w) × off + w × on`. The study's Switch corresponds to `relative` and `loop_vs_last`. The field `selected` belongs to a different comparison.

For the average, take the log odds `m = log(P(A) / P(B))`. It is positive when A is favored. The four orientations are `+, −, −, +`. Swapping the options or reversing the question flips the sign. Doing both restores it. Printing B first repeats the four signs. Average the signed margins, then restore the view's sign. That alignment uses the known transformations. The numerical answer enters only when scoring.

For 37 versus 35 the four **aligned** margins, rounded, are `+0.10070, −0.12612, −0.25987, +0.26533`. Their mean is about `−0.00499`. The average favors the wrong orientation by a small margin. The script compares products of aligned probabilities, equivalent to comparing the sum of their log odds with zero. It uses exact fractions for the recorded decimals and stops on ties. The original model's floating-point calculations remain outside this check.

**Scope.** This exercise uses previously published results. Writing down a prediction now helps you learn how a test works. It does not turn the replay into a new blind experiment. The script neither refits the plans nor generates new predictions from the checkpoint. The study's [verification programs](https://github.com/LocalSymmetry/gnomon-public/tree/530d33b743366d6c5b55cedd48b8ab77a4e78933/results/loop-composition#reproduce-the-central-checks) start from different stages of the calculation. Their authors identify the missing inputs under “Where verification starts.”

### Change one assumption

If you came straight here, [set up the local replay](#run-it-locally) and [see how the average works](#how-the-average-works) first.

Does the average work just because it sees more views? Try an *ablation*, a comparison that removes one part of the procedure. Leave the same eight views, probabilities, final sign conversion and answer key in place. **Omit the sign changes before averaging**. Evidence for the same number can now point in opposite directions.

Predict a lower score on the main set. A tie or an increase in the total would refute this prediction. Stop on a missing view, a failed checksum or a tied choice.

~~~sh
python3 -I docs/paired_view_audit.py --check-alignment
~~~

<details>
<summary>Check the result after you make a prediction</summary>

~~~text
average -> unaligned: 512 -> 280, 0 fixes, 232 regressions, 29 groups changed
  Both correct: 280. Both wrong: 0.
~~~

All eight views of each affected pair changed together. The drop of 232 views is **29 out of 64 pairs**. Keeping the same views was insufficient to preserve the score here. This is a deliberately altered scoring rule on saved data. It says nothing about changing the model's ability to reason. Add `--rows` to inspect the letters.

</details>

**Next check.** Predict whether Switch still beats Last only with different comparison words. Run `python3 -I docs/paired_view_audit.py --split wording`. Also available are `reserve` and `digits`. These are public, previously examined sets. Treat any new hypothesis you form after seeing them as exploratory.

<details>
<summary>Check the wording comparison</summary>

Both get 100 of 128 views right. No group switches. A tie rules out a strict gain on this panel. It leaves open what an alternative rule might do.

</details>

### Audit your own paired data

Two answer files can have the same length and the same total accuracy even when their rows have been shuffled. Suppose both methods miss `x` and get `y` right. Comparing `[x, y]` with `[y, x]` by position invents a fix and a regression. Join by a stable key such as `(split, group, view, trial)`. Make sure the key refers to the same input, answer key and scoring rule on each side.

<details>
<summary>Try a shuffled export and a deliberately missing row in Python</summary>

Here is a separate **synthetic** example. It runs in a Python 3.10+ interpreter without any files. The second export is deliberately out of order. The protocol here requires complete binary scores.

~~~python
from collections import Counter

planned = set("abcdefgh")
base = list(zip("abcdefgh", [1, 0, 1, 0, 1, 0, 1, 0], strict=True))
new = list(zip("hgfedcba", [0, 1, 1, 1, 0, 0, 1, 1], strict=True))

def index(rows):
    scores = {}
    for key, score in rows:
        if key in scores or type(score) is not int or score not in (0, 1):
            raise ValueError("duplicate ID or invalid score")
        scores[key] = score
    if not planned or scores.keys() != planned:
        raise ValueError("check planned, missing and unexpected IDs")
    return scores

old, trial = index(base), index(new)
cells = Counter((old[k], trial[k]) for k in planned)
print("Both right, fixed, regressed, both wrong:",
      cells[1, 1], cells[0, 1], cells[1, 0], cells[0, 0])
~~~

Expect `3 2 1 2`. Reverse either list and the counts should stay fixed. Try `index(new[:-1])` and expect a missing-ID error. That failure is a useful test of the evaluator.

</details>

Before a real run, define how to score refusals, malformed outputs, ties and timeouts. Keep one status per planned key, preserve attempts and report the planned and scored denominators. A justified refusal may be a safety success. Count harms separately. For example, two extra correct answers in a toy triage test would not excuse a newly missed emergency. Set that stop rule before seeing the results. If one of eight answers is unobserved and five of the rest are right, accuracy over all eight is between `5/8` and `6/8` without another assumption. Silently dropping the missing answer changes the question.

## Design a small study

Your subject expertise helps decide **what ought to stay the same** and **what would count as failure**. Start with a comparison in which you can recognize a wrong answer.

| Skill you bring | First project | A result worth sharing |
|---|---|---|
| Proof or discrete mathematics | Derive the sharp regression bounds above. Try a tied score or a missing view. | A minimal counterexample and the corrected hypotheses |
| Statistics or experimental design | Recompute a comparison with equal weight per underlying case instead of per row. | A ranking reversal or a bound on how much the weighting matters |
| Physical or computational science | Change the units of a synthetic measurement and convert the prediction back. | A failure of unit consistency larger than a tolerance set in advance |
| Software or numerical analysis | Permute rows, duplicate an ID or compare float and exact decisions close to a tie. | A small failing input, expected output and regression test |

**A first study you can plan today.** Would printing B first change which number an unedited model selects? This is a test of sensitivity to presentation. Here is one illustrative design, with no new result claimed.

1. **Look for earlier work.** Read the [study](../results/loop-composition/README.md), its cited sources and [CheckList](https://aclanthology.org/2020.acl-main.442/) on behavioral tests. Search the phenomenon under alternative names, check later versions and note who supplied the model, data and method. A replication is useful in its own right.
2. **State the prediction before the run.** Predict that at least one choice changes. Zero changes on the fixed panel refutes this finite prediction. Use one template asking for the larger number. Keep the A and B assignments fixed. Change only their print order. A deterministic comparison of the two numbers should never change. Use it to check the answer key.
3. **Choose cases.** For a small pilot, sample 60 distinct unordered pairs of unequal two-digit integers without replacement. Record the generator and seed, the actual pair list and a random assignment of numbers to letters. Set aside 10 pairs for debugging and seal 50 for a single evaluation. Exclude previously inspected pairs if claiming a fresh test. Keep both renderings together. The size illustrates a workload, with no power guarantee.
4. **Freeze the procedure.** A checkpoint is a saved model version. Pin it, the tokenizer that encodes text, the exact prompts and any template applied before inference. Choose the A/B token IDs and verify spaces and token boundaries. Score which of the two has the larger next-token probability. If the API supplies only text, design a separate text-output study with an explicit parser. Log ties and failures separately. Require all 50 complete pairs for the planned verdict. Otherwise report incomplete results and bounds.
5. **Measure the right thing.** Two renderings × 50 pairs give 100 evaluations. Count disagreements out of 50 pairs. Separately report accuracy in each order, fixes, regressions and failures. An unchanged model can be consistently wrong. A result about ordering does not identify a mechanism or establish mathematical reasoning.
6. **Publish the limits with the result.** Document every tried setting, deviations and any failed pilot. For an exploratory finding, design a new test before making a stronger claim. If the data, costs or release are not authorized, stop with the plan.

<details>
<summary>Try a three-specimen experiment on paper</summary>

Imagine a camera that screens ceramic tiles for cracks. Your goal is to detect cracks on **new tiles**. A1 and A2 are different photographs of the same tile. A value of 1 means cracked. Your proposed rule remembers each development tile's label and predicts 0 for an unseen tile.

| Test photograph | Inspection label | Existing camera flag |
|---|---:|---:|
| A2 | 1 | 1 |
| B2 | 1 | 0 |
| C2 | 0 | 0 |

Predict whether the rule beats the camera. Require a strictly higher score on tiles absent from development. Give the rule development photos A1, B1 and C1 with labels 1, 1 and 0. Then replace them with D1, E1 and F1, carrying the same labels. Work out both scores.

The first split gives 3/3 against 2/3. Reject it. The rule has seen every tile. On the second it predicts three zeroes and loses 1/3 to 2/3. Now replace F1 with C1. The scores stay the same but the split leaks again. **Inspect the specimen IDs on both sides.** A score cannot establish independence. This is a synthetic example.

</details>

<a id="6-evaluate-honestly"></a>

### Protect the comparison

- **Train, develop, test.** Training fits parameters. Development selects prompts, models and settings. A held-out test estimates performance after those choices are frozen. If you tune on test outcomes, move them to the development record and get a fresh test. A public benchmark may already have appeared in training.
- **Choose the split to match the claim.** To study new specimens, keep every reading of a specimen together. To predict the future, train only on information available at the forecast date and test later. Fit imputers, normalization and feature selection on training data alone. Check overlap after deduplication. See [leakage in ML-based science](https://reproducible.cs.princeton.edu/) and [grouped and time-aware splits](https://scikit-learn.org/stable/modules/cross_validation.html).
- **Separate sources of uncertainty.** The replay counts are exact descriptions of fixed records. To estimate a difference on future independent groups, one option is a [paired bootstrap](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.bootstrap.html). Use the independent group as the unit. Resample whole groups with replacement, keep both methods and all related views together and recompute the prespecified statistic each time. Report the sampling assumptions, weighting, number of draws, seed, interval method and limitations. Very small, dependent or selected samples can make such intervals misleading. Report variation across training seeds separately. Repeated prompts do not multiply the number of independent cases.
- **Challenge the proposed explanation.** Include a simple rule and an unedited model. For a model with a small trainable update (an *adapter*), compare the original and quantized baselines, the adapter with and without repeated passes, and an alternative matched for compute where feasible. Log input and output lengths, effective block visits, search attempts, time and cost. Report accuracy, loss, subgroup differences and safety failures separately. Tune on development data and disclose unequal resources or multiple comparisons.

**Try the sampling decision in [Study 2 of the Research companion](https://localsymmetry.github.io/hidden-information-book/study02.html#are-fifteen-pairs-fifteen-trials).** Thirteen of 15 pairs agree with a fixed ordering of six people. Each person appears in five comparisons. Treating the comparisons as independent fair coins gives a one-sided probability of about 0.00369 for at least 13 agreements. If all six-person rankings are equally likely, 20 of the 720 possible rankings qualify, or about 0.02778. At a 1% threshold, the choice of unit changes the decision.

For a fuller protocol use the [REFORMS checklist for ML-based science](https://reforms.cs.princeton.edu/) and the [NeurIPS paper checklist](https://neurips.cc/public/guides/PaperChecklist). The [preregistration guide](https://www.cos.io/initiatives/prereg) explains how to separate predictions from exploratory analyses. A dated local plan is useful even when a public registration would expose restricted material.

## Decide what to share

Make this decision **before collecting data, before sending anything to a service and again before release**. New outputs can carry risks the inputs did not.

| Check | If the answer is uncertain or unsafe |
|---|---|
| Who could benefit or be harmed? What costs would a false positive, false negative or misuse impose? | Narrow the question, consult affected people or relevant experts, and define an unacceptable failure that stops the study. Keep consequential applications out of a pilot. |
| Are collection, analysis, hosting and redistribution each allowed? | Check consent, institutional review requirements, contracts, licenses and provider terms for each use. Public visibility alone does not grant permission. Start with a synthetic substitute. |
| Could prompts, filenames, logs, small groups, weights or identifiers expose people, secrets or embargoed results? | Minimize and restrict access, define retention and deletion, and review outputs for disclosure. A pseudonym or a hash can still link records. Check for disclosure across releases too. Two overlapping tables that differ by one person can reveal that person’s outcome by subtraction. |
| Could releasing the artifact enable harmful use even if it is licensed? | Hold the risky details. Seek appropriate safety review and consider a summary, a harmless example or controlled access. Record what others cannot verify. |

**Example.** A colleague offers a table of unpublished instrument readings. One column contains operator names and the agreement allows local analysis only. Do not paste rows into an AI assistant, issue or cloud notebook. A data use agreement for local analysis cannot authorize an upload. Ask the authorized data steward which uses and outputs are allowed. Demonstrate the pairing bug with invented IDs and scores instead. If a secret or private record was already exposed, stop further sharing, restrict access, notify the responsible owner privately and follow the incident process. Revoke or rotate exposed credentials through the owner.

Treat model repositories, notebooks, dependencies and generated code as software you must review. Inspect code before executing it, pin versions, isolate the environment, prefer non-executable weight formats where supported and avoid unreviewed remote code and [pickle files](https://huggingface.co/docs/hub/en/security-pickle). Keep credentials out of prompts, notebooks, shell history and public logs. Grant only the access needed for the approved work.

**When using AI assistance**, record consequential uses such as selecting examples, producing labels, writing a checker or drafting text. Keep a human accountable for the inputs, citations, calculations and release decision. Verify references at the source and test generated code against a known answer and a known failure. Follow the venue's disclosure and authorship rules. An assistant's agreement with its own output adds no independent evidence.

For longer projects, use [Datasheets for Datasets](https://arxiv.org/abs/1803.09010), [Model Cards](https://arxiv.org/abs/1810.03993) and the [NIST AI Risk Management Framework playbook](https://www.nist.gov/itl/ai-risk-management-framework/nist-ai-rmf-playbook) to document intended use, exclusions, mitigations and who will respond if something goes wrong.

## Write a research note

Make it easy for someone else to check one thing. A small note can be enough.

> **Averaging improved the total and reversed two correct answers.** I replayed Gnomon's Ouro-1.4B fitting set from the [recorded study](https://github.com/LocalSymmetry/gnomon-public/tree/530d33b743366d6c5b55cedd48b8ab77a4e78933/results/loop-composition) with Python 3.12.14 on CPU. I used [the script accompanying this guide](paired_view_audit.py) with `python3 -I docs/paired_view_audit.py --split fit`. On 32 pairs with four views each, Single got 68/128 and Average got 124/128. The change was 58 fixes and two regressions, both on 37 versus 35, views 1 and 4. All planned rows were present. This is a check of stored probabilities. No fresh inference or accelerator rental was needed. Next I would test a new set of close number pairs.

Before sharing, attach the precise script revision or digest as well as the study revision. The original study snapshot predates this tutorial. Adapt this outline to the work you did. Keep a detailed private record and share only the approved subset.

~~~text
Question and source (authors, URL, revision, table or line)
Prediction, comparator, decision rule and what would change my mind
Inputs, permission, split, grouping, scoring and handling of failures
Code revision, command, environment, seed and resource limits
Observed result, denominator, paired changes, uncertainty and exceptions
Time, resources, actual cost or unknown charges, cleanup status
Limitations, safety checks, withheld material and reason
Contributors, prior work, AI assistance and human checks
Next test, contact for corrections and version history
~~~

**[Join in](../CONTRIBUTING.md).** Start with [a study in the Research companion](https://localsymmetry.github.io/hidden-information-book/companion.html) or a question from your own field. Check [Gnomon's research log](../RESEARCH_LOG.md) and [prior-art charter](../NOVELTY_AND_PRIOR_ART.md). For a safe, public, reproducible observation, look for a related [GitHub issue](https://github.com/LocalSymmetry/gnomon-public/issues) first. If the project accepts this kind of report, use a precise title such as *Paired audit of the Ouro fitting set, 37 versus 35* and include the smallest check. A pull request can add a test or documentation fix. Without an account, keep the note or share an approved copy with a colleague. Never post private data or security details in an issue. Use a restricted ticket with the designated data steward or security contact. For vulnerabilities, use an authorized channel such as [private vulnerability reporting](https://docs.github.com/en/code-security/security-advisories/guidance-on-reporting-and-writing-information-about-vulnerabilities/privately-reporting-a-security-vulnerability) where enabled.

If a result changes, date the correction, identify affected claims, link the corrected record and explain what changed. Notify people who rely on it and check derived releases. Mark any outstanding withdrawal requests. Keep a safe audit trail of negative, incomplete and superseded results. Credit the original contributors. See [Pineau et al.](https://www.jmlr.org/papers/v22/20-303.html) on reproducibility in machine learning.

**Example correction to a hypothetical slide.** “29 December 2026. I wrote ‘43 number pairs changed answers.’ That count was for a change of method. Comparing the letters for every main pair shows 16 with changed answers. I corrected the table and caption. The earlier handout still needs replacement.” This is an example of correcting a secondary summary. The study distinguishes the quantities.

## Decide whether to run

**Do you need a GPU?** The pairing question above needs only stored predictions. Stop there if that is your question. A *capacity test* asks something different, such as whether a particular model fits in memory and finishes a short workload. It measures feasibility. A *quality evaluation* needs a baseline and scored data.

### A spending decision you can make on paper

Suppose you want to know whether a named model fits on one GPU and finishes two benchmark phases in ten minutes. Decide in advance that both phases must return usable records within the time limit. Your alternative is to debug the scoring code locally for no rental cost and leave model fit unknown. Use this decision rule **before** requesting a machine. Proceed only with permission, approved inputs, an enforced limit covering the risk, an owner watching the deadline and a way to recover the result and release the resource. Otherwise stay local.

**Hypothetical quote in USD.** One GPU costs $2 per billed hour. The entire allocation, including startup and export, is limited to 15 minutes. Assume no taxes, minimum charge or rounding, no retries and at most $0.20 in other charges, including storage, CPU, memory and transfer.

| Check | Decision |
|---|---|
| Approved maximum $0.75, effective provider cap $0.75, other conditions satisfied | `1 × 2 × 15/60 + 0.20 = $0.70`. Fits with $0.05 left. This is a planning decision only. |
| Transfer is unpriced or storage can persist indefinitely and the cap excludes it | Stop. The $0.70 upper bound no longer follows. |
| A credit balance is visible but paid overages remain possible, or the account owner has not approved the run | Stop. A credit, alert or local timer cannot authorize a charge. |

**Example plan.** “Capacity check only. One worker, one device, one attempt. Owner present. Allocate no earlier than 14:00 UTC on the agreed date. Stop work at 14:10, export partial results, release immediately and verify by 14:15. An independent service-side expiry bounds the entire allocation. Stop earlier if price, assignment, data permissions or ownership differ. Confirm no remaining compute or storage and reconcile the bill when it posts.”

**Example decision record.** “No launch. Transfer cost was unknown. No resources created, $0 spent. Fit and speed remain unknown. Obtain an all-in quote and verify termination controls before reconsidering.” If the provider cannot enforce the bounds your project needs, choose another route. Do not rely on a precise teardown time in an estimate without a mechanism to enforce it.

**Test the cleanup plan.** A simulated dashboard shows zero active workers and one new billable disk. Is the job closed? No. Identify the disk using the owner's inventory, verify the export and resolve retention or removal with the owner. A release receipt with a delayed invoice means *accounting pending*. Close only after checking the line items. A matching total can conceal an unexpected charge.

<a id="4-size-and-cost-the-real-job"></a>

## Size and cost the job

An *accelerator* is a device such as a GPU. *VRAM* is its device memory. A model's *parameters* are the stored numbers that define its behavior. *Inference* runs the model with fixed parameters. *Training* changes parameters and usually requires additional memory.

| Work | Start here | First check |
|---|---|---|
| Proofs, scoring, data preparation, tiny models | Local CPU or ordinary continuous integration | Known-answer case plus a deliberate failure |
| Quantized inference, comparing saved adapters | Local GPU or a candidate 16–24+ GB device | Load the exact model and try the intended context and batch |
| Short adapter training | Consider 24–48+ GB if the working set demands it | One forward pass, backward pass and optimizer step |
| Large contexts, activation capture or higher precision | Consider 48–80+ GB or a different design | Measure a representative peak, including temporary buffers |

These device classes are starting points for investigating a roughly 30-billion-parameter model. Some configurations require more. Start with a much smaller model to debug your method. A successful small test cannot certify the larger one.

### Estimate memory

Weight payload in bytes is approximately `parameter count × bits per weight / 8`. These are decimal GB. A GiB is `2^30` bytes.

| Parameters | 16-bit weights (BF16) | Ideal 4-bit weights |
|---:|---:|---:|
| 7 billion | 14 GB | 3.5 GB |
| 14 billion | 28 GB | 7 GB |
| 30 billion | 60 GB | 15 GB |

Quantization stores many weights at lower precision. Allow for scales, metadata, higher-precision tensors, the runtime, temporary activations and attention memory. Two 16 GB cards do not automatically give a single model 32 GB. Data parallelism replicates a model. Splitting one model across devices requires explicit support and incurs communication costs.

For a conventional dense key/value (KV) cache, a useful first estimate is `2 × layers × batch × cached tokens × KV heads × head dimension × bytes per element`. For 32 layers, one sequence, 4,096 tokens, eight KV heads of width 128 and two bytes per element, that is 0.5 GiB **in addition to weights**. Check the actual cache layout, sliding windows, shared layers and offload. Measure device placement and peak VRAM, including memory outside the training library. [PyTorch's CUDA notes](https://docs.pytorch.org/docs/2.16/notes/cuda.html) distinguish allocated tensor memory from memory reserved by the allocator.

**What an adapter saves.** An adapter is a small trainable addition to a model. [LoRA](https://arxiv.org/abs/2106.09685) represents the update to a matrix of shape `d_out × d_in` with two low-rank factors. With rank `r` that is `r(d_in + d_out)` learned weights for the update. For a 4,096-square matrix at rank 8, that is 65,536 instead of 16,777,216. The base still has to run. Revisiting a shared block can add compute and stored activations without adding weights. [QLoRA](https://arxiv.org/abs/2305.14314) trains adapters through a frozen quantized base.

A [GGUF](https://github.com/ggml-org/llama.cpp) file commonly serves inference. Some engines can apply compatible adapters. For training, verify the checkpoint, target modules, quantization kernels and gradient support in your [training backend](https://huggingface.co/docs/peft/developer_guides/quantization). A test with a different model, context or precision answers a different capacity question.

<a id="example-job-cost-model"></a>

### Estimate time and money

For each worker, multiply device count by **billed** hours by price per device-hour. Sum across workers. Add billable CPU, RAM, setup, storage duration, network, minimums, tax, failed attempts and any other uncovered items without double-counting bundled charges. Apply credits only to eligible items. For a home machine, consider electricity. If reporting energy, specify what you measured, over what interval and with which boundaries.

For a rough **decode-only** estimate, 1,000 questions × 128 generated tokens ÷ 20 tokens/second is about 1.78 GPU-hours on one hypothetical GPU. Four identical workers at perfect utilization could reduce elapsed time to about 0.44 hours while still using 1.78 GPU-hours. At $0.20 per GPU-hour that is about $0.36 for decoding. Loading, reading the prompt (*prefill*), scoring and retries are extra. The A/B replay above needs no generation at all.

Re-estimate from measured end-to-end examples per second on a representative batch. Record startup separately and include export, cleanup and a contingency. Freeze the allowed cost, time, attempts and concurrency **before** scaling.

<a id="2-where-to-find-compute"></a>

## Where to find compute

**Checked 29 December 2026.** Check the product, account, region, eligibility, expiration and current quote each time. USD figures describe particular examples or published prices.

**Looking for a grant or an open-source program?** Use the [compute access directory](research-compute-access.md). It separates accelerators, API credits, cloud accounts, research allocations and coding tools. A grant can cover the wrong service, and a funded account can have zero GPU quota.

<a id="a-use-the-hardware-you-already-have"></a>

### Local hardware and public CI

Try a laptop first. An existing GPU may handle a small training job or a model stored at reduced precision. Check free memory and disk space before downloading. If your institution has a research computing service, ask about supported environments, data classifications and allocation rules. [GitHub Actions](https://docs.github.com/en/billing/concepts/product-billing/github-actions) supports normal build and test workflows with standard hosted runners for public repositories. Check storage, larger runners and other charges separately. Use it for project checks, such as `python3 -I -B tests/test_paired_view_audit.py -v` from the repository root.

<a id="b-consumer-google-colab-check-benefits-before-buying-anything"></a>

### Google Colab

[Consumer Colab](https://colab.research.google.com/) offers temporary notebook runtimes with dynamic limits. Check your [plan and balance](https://colab.research.google.com/signup) before buying anything. Some eligible [Google AI Ultra plans](https://support.google.com/accounts/answer/16286513) list 1,000 or 2,000 Colab compute units. Verify your own entitlement. Colab Enterprise and cloud virtual machines have separate billing arrangements.

Compute units (CU) measure usage. If a runtime quotes `r` CU per hour and you have `U` usable units, `U/r` hours is an ideal estimate at a constant rate. It is neither guaranteed runtime nor a hard job limit. Include setup, concurrent sessions and the possibility of reclamation. Check balances before and after. Avoid automatic top-ups, upgrades or switching to another billing project.

1. Before connecting, check the [FAQ and restrictions](https://research.google.com/colaboratory/faq.html) and [consumer terms](https://colab.research.google.com/pro/terms). Inspect **Manage sessions** and note any existing jobs. Confirm your [approval, spending limit and independent stop plan](#decide-whether-to-run). Respect usage limits. Avoid keepalive tricks, multiple accounts or prohibited distributed workers.
2. For an authorized test, start on CPU. Check the rate before requesting an accelerator. Record the session identity and assigned device. On NVIDIA runtimes, use `nvidia-smi` and check device visibility inside the actual application. Being assigned a GPU does not mean the application uses it.
3. Export only the intended artifacts and verify the copies. **Check the scope before stopping anything.** The FAQ describes **Disconnect and delete runtime** as resetting all managed virtual machines assigned to you. Avoid a broad reset. In **Manage sessions**, match the specific disposable session to your record. Use a stop action only if it clearly targets that authorized session. If the identity or scope is unclear, contact the authorized owner or support immediately and keep the independent deadline in force.
4. Confirm the session has disappeared or is reported terminated. Check that unrelated sessions are untouched. Reconcile usage and any charges, including after an export failure. Closing a tab provides no evidence of release.

<details>
<summary>Check what a PyTorch notebook can see</summary>

Only in an approved NVIDIA environment that already has PyTorch installed, run this cell inside your application's environment. The output belongs in your private record. Check the visible device count and model against your plan. Stop on a mismatch. A successful device check establishes neither free memory nor model placement.

~~~python
import platform
import torch

print(platform.python_version(), torch.__version__)
if not torch.cuda.is_available() or torch.cuda.device_count() < 1:
    raise RuntimeError("No CUDA device visible. Check the assignment.")
for index in range(torch.cuda.device_count()):
    device = torch.cuda.get_device_properties(index)
    print(index, device.name, round(device.total_memory / 2**30, 2), "GiB total")
~~~

</details>

<a id="official-automation-cli-api-and-mcp"></a>

<details>
<summary>Optional automation with the Colab CLI, REST API or MCP</summary>

The [official CLI](https://github.com/googlecolab/google-colab-cli) documents Linux and macOS support. Windows users can use the notebook interface. If you choose the CLI, review the official package, [uv](https://docs.astral.sh/uv/) installation instructions, version and requested account scopes. The following commands inspect an installed client and an authorized account. Keep the output private.

~~~sh
colab version
colab run --help
colab usage
colab sessions
~~~

The [run command](https://github.com/googlecolab/google-colab-cli/blob/main/docs/05_run_command.md) provisions a fresh runtime and normally releases it. Its documented timeout measures **silence between outputs**. A script that keeps printing can run beyond the intended duration. Use an independent absolute deadline, a finite workload and a cleanup check. Never treat an idle timeout as a spending limit.

For a job with saved artifacts, choose a unique session name and verify it is unused. After explicit approval, the lifecycle is `colab new`, `colab exec`, `colab download`, then `colab stop` on that exact session using `-s NAME`. Inspect each command's help before use. Confirm ownership after creation and arrange cleanup even if execution or download fails. Recheck `colab sessions` and `colab usage`. A session log can contain private inputs, paths and outputs. Do not export it by default or mount an entire personal drive.

The [REST API](https://developers.google.com/colab/api/reference/rest) and [MCP tools](https://developers.google.com/colab/api/reference/mcp) use the same account boundaries. Inspect subscription and eligible specs before assigning hardware. For [REST creation](https://developers.google.com/colab/api/reference/rest/v1beta/runtimes/create), give each logical request its own UUID4 `requestId`. If a response is lost, reconcile the original operation and assignments before retrying. An execution timeout can leave remote code running. Keep the session and execution identifiers so you can reattach or stop only your job.

</details>

<a id="c-kaggle-notebooks-a-separate-free-allocation"></a>

### Kaggle Notebooks

[Kaggle Notebooks](https://www.kaggle.com/code) can support short public-data experiments. Check [GPU usage guidance](https://www.kaggle.com/docs/efficient-gpu-usage), the editor and session manager for your live quota and available devices. Verify any [linked-plan benefit](https://www.kaggle.com/blog/level-up-your-compute-more-gpu-hours-on-kaggle-wit) before relying on it. Hardware menus change, as the [P100 retirement announcement](https://www.kaggle.com/product-announcements/735239) illustrates. If you see two [T4 cards](https://www.nvidia.com/en-us/data-center/tesla-t4/), plan around 16 GB **per card**. Check the visibility of every notebook version, dataset, output and secret before saving or sharing. Stop the session when done.

<a id="d-modal-small-recurring-compute-credits-and-parallel-jobs"></a>

### Modal

[Modal's Starter plan](https://modal.com/pricing) lists $30 of monthly compute credit. Functions and Sandboxes can consume it. Token-billed Model APIs charge from the first request. A [workspace budget](https://modal.com/docs/guide/budgets) caps gross usage before credits. The workspace **spend limit** caps net out-of-pocket charges. For a credits-only plan, have the authorized owner verify a $0 net limit and what it covers. Stop if this cannot be confirmed. Do not change a shared workspace's limits on your own.

| GPU | Listed USD per GPU-second | USD per GPU-hour | Ideal GPU-hours for $30 |
|---|---:|---:|---:|
| L40S | 0.000553 | 1.9908 | 15.1 |
| A100 80 GB | 0.000747 | 2.6892 | 11.2 |

These are GPU-only calculations. Four L40S devices for one billed hour cost about $7.96 before other resources. Include CPU, RAM, startup, idle grace periods, storage and egress. Bound worker count and retries, avoid persistent endpoints and verify workers have scaled to zero.

<a id="e-rental-marketplaces-paid-only-when-independently-budgeted"></a>

### Paid rentals

Compare actual offers from [Vast.ai](https://vast.ai/pricing) and [Runpod](https://www.runpod.io/pricing) on the same workload. Check availability, verification, location, interruption risk, bandwidth, driver support, disk and RAM. A low hourly price can lose its advantage on a failed download. Avoid automatic reloading of funds. Treat an unfamiliar marketplace host as unsuitable for secrets, private datasets or proprietary work.

For four one-GPU workers running five billed hours each, illustrative quotes of $0.20, $0.48 and $0.77 per GPU-hour imply $4.00, $9.60 and $15.40 in GPU charges. **These are arithmetic examples**, with no claim about today's market median. Check [Vast instance management](https://docs.vast.ai/documentation/instances/manage-instances) and [Runpod billing](https://docs.runpod.io/accounts-billing/billing) and [storage](https://docs.runpod.io/pods/storage/types). Stopping compute can leave disks, volumes or addresses billable. Recover verified outputs and remove only authorized disposable resources.

<a id="3-open-research-compute-support"></a>

## Research compute support

Match the resource to the question. The [access directory](research-compute-access.md) includes eligibility, application links, restrictions, paid transitions and a [worked request for a small allocation](research-compute-access.md#what-to-put-in-a-request).

| Your immediate goal | First places to check |
|---|---|
| Run your own experiment without a university sponsor | [AMD Developer Cloud and Modal for Builders](research-compute-access.md#hardware-access). For other hardware, compare [Lambda, Nebius and Intel](research-compute-access.md#additional-equipment-and-research-grants). Check who can apply. |
| Maintain an open-source project | [OpenAI Codex, Claude and OSU Open Source Lab](research-compute-access.md#open-source-and-maintainers) support different kinds of work. Microsoft’s direct Azure open-source application was closed when checked. |
| Study the behavior of a hosted model | [OpenAI Researcher Access, Anthropic research programs and other API options](research-compute-access.md#hosted-inference). Verify access to the outputs your test requires. |
| Use academic or student cloud credits | [Microsoft Azure, Google Cloud and AWS](research-compute-access.md#cloud-programs). Check accelerator quotas separately. |
| Run a larger study with an eligible institution | [Research allocations](research-compute-access.md#research-allocations) including NSF ACCESS, NAIRR, EuroHPC and [national programs](research-compute-access.md#other-national-routes). |
| Share a small public demo | [Hugging Face Spaces and ZeroGPU](research-compute-access.md#demos-and-teaching). Hosting and use have different rules. |

In an application, give the hypothesis, baseline, local limitation, pilot rate or labeled estimate, device-hours, data governance and what you will report if the idea fails. Include verification, export and cleanup. Get the project's permission before applying or promising release.

<a id="5-make-a-cluster-out-of-experiments-not-infrastructure"></a>

## Run and recover a bounded job

**Before allocation**, write a run manifest. It is a record of what you intend to do. A manifest cannot enforce a billing limit. Keep the full version private if it contains identifiers or sensitive details.

| Record | Minimum useful detail |
|---|---|
| Purpose and stop rule | Question, comparator, planned cases, primary metric, failure policy and decision threshold |
| Inputs | Model, tokenizer and adapter revisions and file digests, frozen split and approved use |
| Execution | Code commit and local changes, dependency lock, drivers, backend, precision, seeds, prompts and decoding options |
| Training where applicable | Sequence length, batch, accumulation, learning rate, optimizer, adapter rank and target modules, checkpoints and evaluation schedule |
| Bounds | Owner, UTC start and deadline, devices, concurrency, retry limit, maximum paid spend and credit use, enforcement and independent cleanup plan |
| Evidence | Destination, row keys, expected files and validation tests, telemetry, retention, publication permissions and correction owner |

A seed is useful for investigation. [PyTorch documents limits on determinism](https://docs.pytorch.org/docs/2.16/notes/randomness.html) across releases, platforms and devices. Define tolerances and repeat runs where needed.

**During the job**, separate download, warm-up, execution, scoring and export times. Record device model, quantity, actual layer placement, peak device and host memory, token counts, failures, costs and quota use. Keep a local or approved external checkpoint after each bounded batch. For parallel evaluation, partition the planned IDs into disjoint shards. Verify the union, catch duplicates and require the same locked settings. Resume only missing work under the declared retry policy. Never rerun an unfavorable answer to improve the score.

**On every exit**, including a timeout or a broken connection, save what you safely can within the deadline. Confirm the copy opens and its digest matches. Check the content against the expected rows and schema. Release only resources this job owns, even if the export fails. Mark missing evidence as lost. Inspect sessions, workers, endpoints, volumes, snapshots, addresses and schedules. Record termination evidence and reconcile the provider's final accounting. If charges are delayed, mark them pending. Escalate a stuck or unknown resource to the authorized owner immediately.

<a id="gnomon-measured-accelerator-pilot"></a>

## What happened on an L4

**The process finished. The speed measurement is missing.** On 29 December 2026, Gnomon [reported a consumer Colab pilot](https://github.com/LocalSymmetry/gnomon-public/blob/530d33b743366d6c5b55cedd48b8ab77a4e78933/docs/consumer-compute-guide.md#gnomon-measured-accelerator-pilot). The authors reported a successful exit, but the benchmark output was lost. **Throughput remains unknown.**

| Field | What the original account supports |
|---|---|
| Assignment | One NVIDIA L4 with 22.5 GiB usable VRAM. The runtime panel displayed 53.0 GB host RAM and 235.7 GB disk. |
| Model | [Muse Glimmer 1.5 30B](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B-INT4), about 29.6 billion parameters including the perception encoder. The [GGUF file](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B-GGUF/blob/916bf4e6737f6e99751310a7d4c569f21da516aa/Muse-Glimmer-1.5-30B-INT4-Q4_K.gguf) was `Muse-Glimmer-1.5-30B-INT4-Q4_K.gguf`, 15,686,273,440 bytes. |
| Software and invocation | [llama.cpp b13494](https://github.com/ggml-org/llama.cpp/releases/tag/b13494), commit `22089e2`. The reported command was `llama-bench -m model -ngl 99 -p 512 -n 128 -r 2 -o json`. |
| Timing and process | Download 235.89 s, cell 333.25 s, successful exit and `BENCHMARK_COMPLETE` marker. Total allocation time, placement and peak VRAM were not captured. |
| Accounting | Panel quote 2.73 CU/hour. Visible balance fell by 0.23 CU immediately after teardown. Zero active sessions and estimated 0 CU/hour were reported. Final debit was not independently established. |

The publisher lists SHA-256 `ded20b3bb3e98b9872a53e6e4c59b4b2e4c77d793c9559ac5c534d415addeb91`. There is no independent digest of the pilot download. The flag `-ngl 99` requested GPU offload. It cannot tell us where the layers actually ran.

**Try a second paper check.** Subtract the download time from the cell time. The remaining 97.36 seconds include unknown overhead. Dividing 128 tokens by that remainder would manufacture a speed. At a constant quoted rate, 15 minutes would use about 0.68 CU. That estimate cannot recover the final debit either.

<details>
<summary>How to capture and check a future benchmark</summary>

For a separately authorized run, start with a small compatible local file and a reviewed, pinned executable. Confirm the file digest, device and exact installed options first. [llama-bench](https://github.com/ggml-org/llama.cpp/blob/b13494/tools/llama-bench/README.md) measures prompt processing (`-p`) and token generation (`-n`) separately here. These synthetic operations do not measure answer quality.

The example below starts a process **only when you call the function**. It assumes a local file named `model` and a compatible `llama-bench` on your trusted path. Use a fresh output directory. The 120-second timeout covers only this child process. Keep the independent resource deadline in force.

~~~python
import json
import math
import subprocess
from pathlib import Path

def capture_bench(folder, expected_build):
    if not isinstance(expected_build, str) or not expected_build.strip():
        raise ValueError("Supply the pinned build_commit string")
    out = Path(folder)
    out.mkdir(exist_ok=False)
    command = ["llama-bench", "-m", "model", "-ngl", "99",
               "-p", "512", "-n", "128", "-r", "2", "-o", "json"]
    (out / "command.json").write_text(json.dumps(command), encoding="utf-8")
    raw = out / "bench.json"
    with raw.open("wb") as stdout, (out / "stderr.txt").open("wb") as stderr:
        subprocess.run(command, stdout=stdout, stderr=stderr, timeout=120, check=True)
    rows = json.loads(raw.read_text(encoding="utf-8"))
    expected = {(512, 0), (0, 128)}
    if not isinstance(rows, list) or len(rows) != 2:
        raise ValueError("Expected two benchmark rows")
    if {(r["n_prompt"], r["n_gen"]) for r in rows} != expected:
        raise ValueError("Wrong benchmark phases")
    for r in rows:
        if (r["build_commit"] != expected_build or r["model_filename"] != "model"
                or r["n_gpu_layers"] != 99):
            raise ValueError("Unexpected build, file or offload request")
        samples = r["samples_ts"]
        if not isinstance(samples, list) or len(samples) != 2:
            raise ValueError("Expected two rates per phase")
        for rate in [r["avg_ts"], *samples]:
            if type(rate) not in (int, float) or not math.isfinite(rate) or rate <= 0:
                raise ValueError("Expected a finite positive rate")
    return rows
~~~

For an approved attempt, pass a new folder name and the exact `build_commit` string recorded in advance for your build, including its abbreviation length. For example, `capture_bench("attempt-001", expected_build)` saves both output streams even on most failures. Treat an exception, truncated file or failed export as an incomplete run. This is a basic format and identity check. Check file digests, reported averages, repetitions, options, assignment and telemetry against your manifest. Even valid JSON can come from the wrong experiment. Export the checked files, device evidence and status before teardown, then confirm you can reopen them outside the runtime. Keep sensitive diagnostics private.

</details>

<a id="7-final-checklist"></a>

## Final checklist

- [ ] I can state a question, a fair baseline and an observation that would change my mind.
- [ ] I tried the smallest case, including a deliberate failure.
- [ ] I checked prior work, attribution, permissions, affected people and reasons to withhold.
- [ ] I fixed the inputs, code, grouping, scoring, failure policy and analysis before testing.
- [ ] I recorded the experimental unit, uncertainty, costs, safety outcomes and negative results.
- [ ] If I allocated resources, I verified authorization, spending controls, deadline, recovery and cleanup. I identified any unsettled charges.
- [ ] Someone else can follow my record and see exactly what remains untested.

**A useful first contribution can be one row.** Explain why that row changes a claim, show how to reproduce it safely and credit the work that made the check possible.
