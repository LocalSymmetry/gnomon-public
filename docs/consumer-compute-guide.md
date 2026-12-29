# Consumer-grade research compute: a Gnomon field guide

**Goal:** make useful, reproducible machine-learning experiments possible without a dedicated GPU server or a large cloud bill. Research is not restricted to people with a large lab. A reproducible counterexample, a clean benchmark shard, or an independent check can move a question forward without expensive hardware.

**Services and indicative prices checked 29 December 2026 (USD).** Availability, entitlements, provider rules and prices change. Check the live account and quote before allocating a machine. No provider sponsorship or performance endorsement is implied.


## A 30-minute route into the work

Choose one small question and publish what you can establish, not what you hope is true.

| Time | You have no GPU | You have a local or covered GPU |
|---|---|---|
| 0-10 min | Read one Gnomon result or benchmark statement; identify its assumptions | Do the same; check the device, runtime and current allowance |
| 10-20 min | Reproduce a tiny calculation, check a citation, or independently audit the evaluator | Run a tiny, matched public-model fixture and record memory/time |
| 20-30 min | Write a failing example, discrepancy or replication receipt | Save the result and shut the accelerator down |

These are useful contributions even if you cannot train a model, afford a subscription, or devote a whole weekend. Use [Gnomon's public results](https://github.com/LocalSymmetry/gnomon-public) as a starting point. A good issue or pull request, when the project accepts them, states the exact result, what was tested, a minimal recipe, and what remains uncertain. Include negative results; a failed hypothesis with a small reproducible witness saves other researchers time. Do not reuse held-out labels as development feedback or publish material you lack permission or rights to share.
## 1. Start with the experiment, not the accelerator

A cheap experiment is one that answers a question for less money, not necessarily one that rents the cheapest GPU.

Suppose the question is whether a low-rank adapter on a 30-billion-parameter open-weight language model improves reasoning while retaining its ordinary capabilities. There are four different jobs:

| Job | First place to run it | What makes it useful |
|---|---|---|
| Debugging, proofs, data preparation, tiny tensor tests | Local CPU; ordinary CI | Catch wrong assumptions before renting a GPU |
| Quantized model inference and adapter comparison | Local GPU or 16-24+ GB accelerator, when it fits | Evaluate a frozen checkpoint and matched prompts |
| Short adapter training / QLoRA | 24-48+ GB; measure on the actual architecture | Update small trainable tensors without storing full optimizer state for the base |
| Longer-context training, large activation capture, full precision evaluation | 48-80+ GB accelerator, if required | Fit the working set, not just the parameter file |

The memory suggestions are **starting points, not requirements or guarantees**. Model dimensions, sequence length, choice of backend, batch size, quantization format, precision, optimizer, gradient checkpointing, KV cache and recurrence change the working set. A 16 GB GPU can evaluate some aggressively quantized 30B models; it is not a reliable choice for training arbitrary 30B adapters.

Use an ordinary machine to prepare every artifact required for a run. Run simple tests, validate the dataset split, freeze the model identifier, and set an explicit time and cost ceiling. Then allocate scarce accelerator time for work that genuinely needs it.

## 2. Where to find compute

### A. Use the hardware you already have

A desktop GPU is a valuable research instrument if the model fits. Quantized inference, small controlled training runs, mathematical simulations, and comparison of saved outputs can often be done at home. Keep track of electricity if comparing total costs; hardware already owned can have zero incremental rental cost but not zero energy cost.

For reference:

| Model parameter count | BF16 weight payload | Ideal 4-bit weight payload |
|---:|---:|---:|
| 7B | 14 GB | 3.5 GB |
| 14B | 28 GB | 7 GB |
| 30B | 60 GB | 15 GB |

These are decimal GB, computed from parameter count and bits per parameter. A real quantized file also contains metadata, scales, possibly tensors at higher precision, and alignment overhead. A real runtime also needs activations, a cache, allocation overhead, and other working memory. The memory of two GPUs is not automatically one contiguous pool.

Use standard GitHub Actions runners for normal build/test workflows on public research repositories when appropriate. Standard hosted runners for public repositories have included compute; larger runners, storage and other features have separate billing rules. Actions is not a free general-purpose GPU cluster. See [GitHub Actions billing](https://docs.github.com/en/billing/concepts/product-billing/github-actions).

### B. Consumer Google Colab: check benefits before buying anything

[Colab](https://colab.research.google.com/) provides managed notebooks and temporary accelerator runtimes. Its free tier has dynamic capacity and runtime limits. Eligible existing Google AI plans may already include premium Colab access. Google's [Ultra benefit documentation](https://support.google.com/accounts/answer/16286513) lists 1,000 or 2,000 compute units depending on the Ultra tier, along with eligibility restrictions. Do not assume every family member, trial or region has this benefit. Check your own current plan and compute-unit balance on the [Colab plan page](https://colab.research.google.com/signup). This guide refers to consumer Colab, **not separately billed Colab Enterprise or Google Cloud VMs**.

Compute units (CUs) are not GPU-hours. The burn rate depends on the assigned accelerator and runtime shape. If your account has U available units and the selected runtime quotes r units per hour, the ideal runtime allowance is U/r hours. This is an upper bound: queued setup, changes in rate or availability, concurrent sessions and unusable remainder all matter. Record the actual rate and balance change instead of guessing a fixed conversion.

A sensible first run:

1. Create a notebook or use an official Colab client. Work with CPU first when feasible.
2. Confirm the account's quota and selected hardware. Set an absolute wall-time deadline and estimate compute units against your remaining covered balance. Colab does not expose a configurable per-job CU hard cap here; a positive balance and a quoted rate are not a spending guarantee.
3. Request the accelerator from the supported runtime menu. Avoid automatic top-ups, additional subscriptions or Enterprise provisioning.
4. Inspect the assigned device with the following cell, then perform a bounded model smoke test. A hardware check alone is not a language-model benchmark.

~~~python
import platform
import subprocess
import torch

print("Python:", platform.python_version())
print("PyTorch:", torch.__version__)
if not torch.cuda.is_available():
    raise RuntimeError("No CUDA device assigned; stop instead of assuming a GPU.")
for i in range(torch.cuda.device_count()):
    p = torch.cuda.get_device_properties(i)
    print(i, p.name, round(p.total_memory / 2**30, 2), "GiB")
result = subprocess.run(["nvidia-smi"], check=True, capture_output=True, text=True, timeout=30)
print(result.stdout)
print(result.stderr)
~~~

5. Save the experiment's specific outputs outside the temporary runtime, then use Runtime > Disconnect and delete runtime. Check Manage sessions for any remaining assignment you own. Closing a browser window is not teardown. Do not delete another notebook's runtime.

Colab notebooks can time out and be reclaimed, irrespective of subscription. Do not try to evade idle or quota restrictions with keepalive tricks, proxies, multiple accounts or distributed workers prohibited by the free-tier rules. Read the [FAQ and restrictions](https://research.google.com/colaboratory/faq.html) and [consumer terms](https://colab.research.google.com/pro/terms).

#### Official automation: CLI, API and MCP

Google released the [Colab CLI](https://developers.googleblog.com/introducing-the-google-colab-cli/), explicitly supporting agent-driven and terminal-based workflows. The [official CLI repository](https://github.com/googlecolab/google-colab-cli) currently documents Linux and macOS support, not native Windows. Windows users can use the notebook interface or a compatible Linux environment such as WSL, after verifying that the official client and its authentication work there.

For a researcher who has reviewed the terms, authorized account access, verified a positive covered balance and specifically authorized the new runtime:

~~~bash
# Install from the official package registry; inspect the installed version.
uv tool install google-colab-cli
colab version
colab run --help
colab usage         # inspect current quota/rate
colab sessions      # identify already-running assignments

# After preparing smoke.py and approving a bounded accelerator run:
colab run --gpu L4 smoke.py
colab sessions      # confirm cleanup
colab usage         # record aggregate usage again
~~~

This is a lifecycle example, not a command to paste blindly. The official run command allocates temporary compute and is intended to release it when execution finishes. **Its current [run-command timeout](https://github.com/googlecolab/google-colab-cli/blob/main/docs/05_run_command.md) is an idle-output timeout, not an absolute elapsed-time cap.** Put a finite end condition inside the workload, use subprocess timeouts for downloads and model calls, and have an independent absolute deadline and cleanup check. For workflows needing explicit artifact recovery, use a uniquely named session, execute the reviewed script, retrieve only intended outputs and stop that exact session:

~~~bash
colab new -s one-test --gpu L4
# Install any reviewed, pinned dependencies and execute bounded work.
colab exec -s one-test -f experiment.py
colab download -s one-test /content/result.json ./result.json
colab log -s one-test -o experiment.ipynb
colab stop -s one-test
colab sessions
~~~

Do not use the blanket stop command if multiple sessions exist. Capture outputs before teardown because runtime storage is ephemeral. Avoid mounting an entire personal Google Drive or obtaining broad GCP credentials merely to run a public-model experiment. Download public model and dataset files directly from authorized repositories; transfer only reviewed inputs and outputs. A human should review and consent to the required authentication scopes and terms; never copy account tokens into a notebook, command log, or repository.

The official [Colab REST API](https://developers.google.com/colab/api/reference/rest) supports runtime specs, assignment creation, listing, and deletion. The official [MCP reference](https://developers.google.com/colab/api/reference/mcp) also supports kernel sessions and code execution. These interfaces are useful for controlled research automation, not extra entitlement or a method for bypassing limits. API calls are not a reason to grant wider permissions or switch to a paid GCP project. Start with read-only subscription/spec checks, select an eligible accelerator, and use unique creation request IDs. On ambiguous create responses, reconcile using the documented matching request ID and runtime list before retrying. Stateful execution uses a session and execution ID; follow the documented reattachment rules for timeouts, which do not necessarily halt running code. Close only sessions and runtimes created for the authorized job.

### C. Kaggle Notebooks: a separate free allocation

[Kaggle Notebooks](https://www.kaggle.com/code) can be valuable for short experiments, public datasets and reproducible benchmark notebooks.

* Kaggle's [GPU efficiency documentation](https://www.kaggle.com/docs/efficient-gpu-usage) describes a weekly allowance that can be around 30 hours but varies with demand. Verify the actual quota in the notebook editor and session manager.
* The [September 2026 accelerator announcement](https://www.kaggle.com/product-announcements/735239) retired the NVIDIA P100; T4x2 remains a listed accelerator option. Each NVIDIA T4 has 16 GB VRAM. Two cards can benefit explicitly supported model sharding or independent jobs within the allocated notebook, but data parallelism does not add VRAM to a single replica.
* Kaggle has [documented bonus GPU hours](https://www.kaggle.com/blog/level-up-your-compute-more-gpu-hours-on-kaggle-wit) for linked active Colab Pro and Pro+ subscriptions (+15 and +30 hours per week respectively). That is an advertised program, not a confirmed benefit for every Google AI plan. Check the live terms and eligibility, and authorize only the necessary account connection if eligible.
* Save small outputs and notebook versions before a session ends. Do not create duplicate accounts or excess notebook sessions to bypass quotas. Verify that private datasets, model weights, and secrets have not been unintentionally made public.

For workloads needing the full 30B base in higher precision, a single larger-memory GPU is often simpler than a pair of T4 cards. Test the actual libraries and their support for the assigned GPU instead of choosing from total advertised memory.

### D. Modal: small recurring compute credits and parallel jobs

The [Modal Starter plan](https://modal.com/pricing) advertises $30 of monthly compute credits with no subscription fee and a nominal GPU concurrency limit of 10. That can cover a number of short, independent trials. The credits are not a guaranteed allocation, and usage outside the free entitlement may be billed.

Before running, verify the live credit balance, which product consumes those credits, and configure the workspace's **net out-of-pocket spend limit**, not only a gross usage budget. [Modal's budget documentation](https://modal.com/docs/guide/budgets) distinguishes the two. For a credits-only experiment, use a verified $0 net spend limit if the account supports it; if you cannot affirm the net limit, do not launch the job. Keep time/parallelism limits in your worker code as well. Charges can include CPU, RAM, startup, idle grace period, persistent storage, network egress and any other noncovered product. Its token-billed Model APIs are separate from raw GPU functions and are not covered by Starter compute credits.

Illustrative GPU-only math using Modal's listed per-second rates on the check date:

| GPU | Rate per GPU-hour | $30 / rate (ideal GPU-hours) |
|---|---:|---:|
| L40S, 48 GB | 1.99 | 15.1 |
| A100, 80 GB | 2.69 | 11.2 |

Actual covered hours are lower with additional billed resources. With multiple simultaneous workers, count every GPU's hours. A one-hour burst on four L40S cards uses roughly $7.96 of GPU compute before CPU and memory. Check the price of the particular product, region, runtime class and any non-preemptible multiplier. Avoid persistent endpoints, warm pools, reservations, unattended schedules and automatic paid overages for exploratory research. Verify scaled-to-zero worker counts and workspace billing afterward.

### E. Rental marketplaces: paid only when independently budgeted

If a free/included allocation cannot run the experiment, an individual GPU rental may be more economical than a permanent cluster. [Vast.ai publishes changing marketplace GPU prices](https://vast.ai/pricing); [Runpod publishes GPU pricing](https://www.runpod.io/pricing) and [billing/storage terms](https://docs.runpod.io/accounts-billing/billing). Both should be assessed against actual per-job cost, reliability and privacy rather than headline hourly prices.

An illustrative market snapshot at the check date (Vast median, rounded; **not a quote or guaranteed available rate**):

| Accelerator | VRAM GB | Indicative hourly GPU rate | 4 workers x 5 hours, GPU only |
|---|---:|---:|---:|
| RTX 3090 | 24 | $0.20 | $4.00 |
| RTX A6000 | 48 | $0.48 | $9.60 |
| A100 PCIe | 80 | $0.77 | $15.40 |

The amounts exclude storage, network transfer, CPU charges where applicable, taxes, retries, and setup. The cheapest offer may have insufficient disk, RAM, bandwidth, driver compatibility or host reliability. Interruptible offers may disappear before an experiment finishes. Check host verification, machine location and provider security policies; do not treat an unknown marketplace host as a trustworthy place for credentials, restricted research data, or proprietary material. Use public or approved synthetic inputs, only the permissions required, and a temporary isolated environment. Avoid auto-reload payments; reserve explicitly approved funds only. Terminate machines after pulling verified outputs. Stopping a machine may leave billable disks, volumes, or addresses behind; inspect the services that remain before deleting only disposable resources.

## 3. Open research compute support

A concrete public result can make it easier to justify sponsored resources. These are possible applications, not automatic allowances.

| Program | Appropriate request | Eligibility or boundary |
|---|---|---|
| [Modal for Builders](https://modal.com/builders) | A specific reproducible research project, with an estimate and planned demo/report | Open to people with a defined AI project; provider describes typical $1,000-$5,000 credit projects and awards only selectively, sometimes in stages. Not a guaranteed grant. |
| [Hugging Face community GPU grants](https://huggingface.co/docs/hub/en/spaces-gpus) and [ZeroGPU](https://huggingface.co/docs/hub/en/spaces-zerogpu) | Public educational demo, model comparison, research artifact | A Space is a demonstration surface, not a free unattended training cluster. Free personal accounts in good standing (verified email and account age) can host up to two ZeroGPU Spaces under current terms. GPU time is invocation-limited, quota-bound, and eligibility can change. |
| [NSF ACCESS](https://allocations.access-ci.org/allocations-policy) | Formally proposed research that can benefit from shared U.S. research infrastructure | Read current institutional-affiliation, organizational email, security and role rules. Unaffiliated applicants are not eligible under the current policy; commercial applicants have extra public-research conditions. Do not invent an affiliation. |

A grant proposal should explain the scientific question, existing open work, which baseline is already reproducible, exact intended evaluation, why the local/included allocation is insufficient, approximate GPU-hours derived from a measured pilot, expected public deliverables, and how favorable and unfavorable outcomes will be reported. Publish weights only where the upstream model's terms and dataset licenses permit it; use applicable notices and attribution. Research on private or sensitive data requires its own authorized process. Do not submit applications or make public commitments without the responsible project's approval.

## 4. Size and cost the real job

**A GGUF file is not automatically a trainable model.** GGUF is commonly used with inference engines such as [llama.cpp](https://github.com/ggml-org/llama.cpp). It can make inexpensive evaluation possible, and some engines support applying compatible LoRA adapters during inference. That does not make a quantized GGUF an ordinary PyTorch training checkpoint. For adapter training, use a compatible base checkpoint and training backend; verify that the architecture, adapter target modules and quantization kernels actually support forward and backward passes. See [Hugging Face PEFT's quantization guide](https://huggingface.co/docs/peft/developer_guides/quantization).

A rank-r LoRA on a linear matrix W with shape d_out x d_in replaces its trainable update with two factors. The trainable parameter count for that matrix is r(d_in+d_out), rather than d_in*d_out. It still needs the frozen base, computation through the model, activations and gradients through the relevant operations. If a block is revisited, the amount of execution and potentially the activations saved for backward grow even when its weights are shared. Parameter efficiency is not automatically compute efficiency.

For example, Meta's [Muse Glimmer 1.5 30B model card](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B-INT4) describes a 29.6B-parameter model including the perception encoder and separates 4-bit inference variants from full-precision research weights. Its [official GGUF](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B-GGUF) is a useful public reference for evaluating hardware availability and inference capacity. The model card's hardware guidance is a starting point, not a certificate that a 30B LoRA fits a particular GPU. A short text-only benchmark can omit a separate vision projector if the model and runtime support text-only inference.

Before an adapter experiment:

1. Run an inference-only test with the exact checkpoint, context length and backend.
2. For training, test one forward/backward/optimizer step. Log peak allocated and reserved memory plus observed device utilization.
3. Freeze sequence length, batch size, gradient accumulation, adapter rank and target modules, optimizer and random seed. An apparently cheap test using a different architecture, context or quantization is not equivalent.
4. Estimate the time and money for the planned training and evaluation from a measured warm run, include setup/checkpoint/restart costs, and give yourself a modest contingency. If a run does not fit, revise its configuration or use a larger machine; do not assume arbitrary CPU offload or multiple devices are free.

### Example job cost model

For worker i, let g_i be its GPU count, t_i the billed wall-clock hours, and p_i the per-GPU hourly charge. Then

    gross cost = sum_i(g_i * t_i * p_i)
                 + CPU + RAM + storage + transfer + other billed items

Net out-of-pocket spend is the bill less eligible applicable credits (never assume every item is covered).

If N questions each generate L tokens on average and an effective single-worker generation rate is R tokens/sec, an initial decode-only estimate is N*L/(3600*R) GPU-hours for a single GPU. It excludes prefill, loading, batching, sampling, prompt-length distribution and evaluation overhead. Refit using measured **end-to-end examples per second**, not isolated decode speed.

For hypothetical arithmetic, 1,000 questions x 128 output tokens at 20 tokens/sec is about 1.78 GPU-hours of decoding. It might finish in ~0.44 wall-clock hours on four identical fully utilized workers, but still consumes ~1.78 GPU-hours. At $0.20/GPU-hour, that is about $0.36 in hypothetical decode-only rental. It is not a measured Glimmer benchmark, a promise of throughput, or the price of a complete experiment.

## 5. Make a cluster out of experiments, not infrastructure

Independent jobs usually scale more cleanly than the model itself. A small research group can use one local controller and a handful of short-lived workers, within provider-specific limits.

* Give each job a manifest: base model/revision and SHA-256, adapter revision/hash, exact frozen data IDs, seed, code/container version, devices, context, generation rules, output path, maximum runtime and cost/credit allowance.
* Shard evaluation by examples or adapter variants. Give each replica its own GPU with enough memory for its working set. Model-parallel sharding is a different operation involving communication and compatibility requirements; use it only when necessary.
* Keep an append-only row for every example, including failures and timeouts. Save a shard summary after bounded batches. Retry only missing rows with the same locked inputs. Do not rerun unfavorable rows to improve a score.
* Store small, resumable checkpoints and metrics in a verified destination. Use supported download/export operations and check hashes before releasing the runtime. Do not leave a machine up solely to hold a model cache.
* Record assignment, start/end time, stage durations, GPU type/quantity, peak VRAM, CPU RAM, input/output token counts, cost or quota units, partial failures and teardown status. Keep account tokens, personal balances, logs with sensitive data and unrelated files out of public manifests.

A simple manifest could look like this (illustrative: fill actual values before running):

~~~yaml
run_id: public-smoke-001
purpose: capacity and throughput smoke test
model: "publisher/model"
model_revision: "<immutable revision>"
model_sha256: "<verified digest>"
adapter: null
dataset_split: "<public frozen split hash>"
seed: 1729
accelerator: "<assigned GPU model>"
worker_count: 1
max_wall_seconds: 900
net_paid_budget_usd: 0
max_compute_units: "<set after checking runtime rate>"
output: result.jsonl
~~~

Do not treat the example's placeholders as a valid launch manifest. Require actual values for a run.

## 6. Evaluate honestly

A throughput smoke test is not evidence that an adapter improves the model. A development set guides design; a separate held-out set is used to test the frozen result. Pin the evaluator, prompts, decoding options, answer extraction rules, and sample IDs. Reuse the exact examples across contenders so the comparison is paired. Include ordinary baseline, quantized baseline, adapter without recurrence, adapter with recurrence, and a matched-compute alternative where applicable; log answer length, costs and safety regressions separately. For recurrence, record effective block visits or another defensible compute measure, not just number of output tokens. Do not compare single-pass and repeated-pass scores at unequal compute without identifying the difference.

Track accuracy and failure rates, paired fixes and harms, end-to-end time, and total cost. Report uncertainty over the actual independent experimental unit; multiple prompt rephrasings of one question do not automatically count as independent replicates. Report negative results and incomplete runs, including which model, architecture or evaluation was tested. Public benchmark subsets may have prior model exposure, and small samples cannot establish broad superiority.


### A contribution that needs no GPU

Here is a tiny CPU-only example of auditing a paired evaluation. Copy the following into a Python interpreter (no installation besides Python needed). The eight example outcomes are **synthetic**, not benchmark results.

~~~python
# Each index is the same question for both models.
base = [1, 0, 1, 0, 1, 0, 1, 0]
new =  [1, 1, 0, 0, 1, 1, 1, 0]
assert len(base) == len(new)
assert set(base + new) <= {0, 1}

paired = list(zip(base, new))
both_correct = paired.count((1, 1))
fixed = paired.count((0, 1))
harmed = paired.count((1, 0))
both_wrong = paired.count((0, 0))
assert both_correct + fixed + harmed + both_wrong == len(base)
assert fixed - harmed == sum(new) - sum(base)
print("Base/new:", sum(base), sum(new), "of", len(base))
print("Both correct / fixed / harmed / both wrong:",
      both_correct, fixed, harmed, both_wrong)
~~~

Expected output:

~~~text
Base/new: 4 5 of 8
Both correct / fixed / harmed / both wrong: 3 2 1 2
~~~

The apparent one-question improvement conceals two repairs and one regression. That distinction is the kind of small audit anyone can contribute. A useful next step is to save or retrieve a published result's paired row-level predictions, verify the common IDs and independently compute the same four counts. If row-level predictions are missing, report the limit instead of inventing a pairing; separately count malformed, missing and timed-out answers under a frozen scoring rule. No new inference is needed.
For a pinned, compatible llama.cpp build, the [llama-bench documentation](https://github.com/ggml-org/llama.cpp/tree/master/tools/llama-bench) illustrates measuring prompt ingestion and token generation separately. Example for a local downloaded GGUF that fits the selected GPU:

~~~bash
llama-bench -m /path/to/model.gguf -p 512 -n 128 -r 3 -ngl 99 -o json
~~~

Read the installed binary's help for version-specific options. Confirm actual layer placement and peak memory. These synthetic throughput measurements exclude some end-to-end stages and do not measure correctness.

### Gnomon measured accelerator pilot

**Completed smoke test; throughput not captured.** On 29 December 2026 Gnomon ran a public-model inference smoke test on a managed consumer Colab runtime. The following values are observations for that assignment, not a promise of availability or throughput.

| Field | Result |
|---|---|
| Accelerator and usable VRAM | NVIDIA L4, 22.5 GiB usable |
| Host RAM and disk | 53.0 GB host RAM; 235.7 GB disk (runtime panel) |
| Estimated rate in runtime panel | 2.73 compute units/hour (quote, not actual metering) |
| Model file and revision | Official public Muse-Glimmer-1.5-30B-INT4-Q4_K.gguf, 15,686,273,440 bytes (~15.7 GB), repository revision 916bf4e |
| Engine and revision | llama.cpp b13494 (22089e2) |
| Download | 235.89 seconds |
| Total cell time | 333.25 seconds (not total allocated time) |
| Benchmark process | Successful exit; BENCHMARK_COMPLETE marker observed |
| Throughput, actual layer placement, peak memory | Not captured; no performance estimate asserted |
| Visible compute-unit debit | 0.23 CU decrease immediately after teardown; final accounting not independently established |
| Teardown | Zero active sessions and estimated 0 CU/hour confirmed; no new charges observed |

The [publisher file card](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B-GGUF/blob/main/Muse-Glimmer-1.5-30B-INT4-Q4_K.gguf) reports SHA-256 `ded20b3bb3e98b9872a53e6e4c59b4b2e4c77d793c9559ac5c534d415addeb91`. This is the publisher's digest, not a separately verified hash of our download. The [llama.cpp release](https://github.com/ggml-org/llama.cpp/releases/tag/b13494) command was `llama-bench -m model -ngl 99 -p 512 -n 128 -r 2 -o json`: 512 prompt tokens, 128 generated tokens, two repetitions and a request to offload all layers to GPU. Actual placement was not captured.

**What failed:** the process exited successfully, but the Colab notebook did not retain the child process stdout. There is no saved throughput measurement. Next time capture stdout explicitly and persist the JSON before deleting the runtime; for example, with an installed, pinned executable and the downloaded file at the path `model`:

~~~python
import subprocess
from pathlib import Path

result = subprocess.run(
    ["llama-bench", "-m", "model", "-ngl", "99", "-p", "512",
     "-n", "128", "-r", "2", "-o", "json"],
    capture_output=True, text=True, timeout=120,
)
Path("bench.json").write_text(result.stdout, encoding="utf-8")
Path("bench.stderr.txt").write_text(result.stderr, encoding="utf-8")
print(result.stdout)
print(result.stderr)
result.check_returncode()
~~~

Validate the captured file as JSON and export it alongside device placement and memory telemetry before teardown. Successful process exit is not proof of measured throughput or correct outputs. No quality evaluation or adapter training is claimed.

At the quoted rate, 15 minutes would consume about 0.68 compute units and 100 units correspond to approximately 36.6 runtime-hours if the rate were constant. These are planning estimates, not measurements or a general Colab conversion. The successful pilot established that this public model can be downloaded and the benchmark invocation can exit on a consumer managed runtime; it also revealed an output capture problem that a second researcher can fix without guessing a score.
## 7. Final checklist

- [ ] We have a specific question and a baseline, and know which evidence would change our mind.
- [ ] We have tested smaller/local components first.
- [ ] We checked accelerator compatibility and the actual credit/rental terms.
- [ ] Provider-enforced spend limits are configured where supported; quotas and estimated credit use have a balance guard, and an independent absolute deadline and concurrency limit bound the job.
- [ ] Our exact model, data split and dependencies are pinned.
- [ ] We know what can be uploaded, shared and released; secrets and sensitive data are excluded.
- [ ] Results are checkpointed and recoverable, including partial and failed runs.
- [ ] Every resource this job created has a recorded owner and a teardown plan.
- [ ] We verified results, cost and termination before declaring completion.

**The guiding principle:** scale only the part of a research question that needs scale. Spend local CPU time on eliminating wrong hypotheses, included accelerator time on discriminating tests, and paid or sponsored resources only on a clearly justified, bounded next experiment. Make the experiment reproducible enough that other researchers can learn from it regardless of whether the idea wins.
