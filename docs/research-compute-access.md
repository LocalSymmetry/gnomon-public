# Finding compute for AI research

**Last updated: 31 December 2026**  
**Directory-wide provider terms last checked: 29 December 2026.** Templar's grant call was checked separately on 31 December 2026; other provider terms have not been rechecked.

*A living companion to [AI research on ordinary hardware](consumer-compute-guide.md) and [Hidden Information](https://localsymmetry.github.io/hidden-information-book/companion.html).*

If you are returning to research after time away, or working without institutional access, start here. We distinguish resources that pay for model calls or coding tools from access to hardware you can program, and grants from an actual allocation. You can contribute to open research before obtaining any of them.

[Hardware](#hardware-access) · [Open source](#open-source-and-maintainers) · [Research allocations](#research-allocations) · [Cloud credits](#cloud-programs) · [Hosted inference](#hosted-inference) · [Coding tools](#research-and-coding-tools) · [Application template](#what-to-put-in-a-request) · [Award checklist](#before-accepting-an-award)

**What must the experiment let you control?** To test whether two prompt wordings give the same answer, a hosted model might suffice. To alter a model's internal layers or measure its device memory, you need access to the model and compatible hardware. For a [paired audit of saved predictions](consumer-compute-guide.md#replay-the-decisions), a laptop suffices.

**[New to Gnomon?](researcher-guide.md)** Start with the [researcher guide](researcher-guide.md) or [brief your agent](research-agent-brief.md). The [Research companion to *Hidden Information*](https://localsymmetry.github.io/hidden-information-book/companion.html) has 14 studies. Start on paper with [six people and 15 comparisons](https://localsymmetry.github.io/hidden-information-book/study02.html#are-fifteen-pairs-fifteen-trials) or [choose a study by field](consumer-compute-guide.md#explore-the-research-companion).

| If you need… | Start with… | What to verify |
|---|---|---|
| A first replication without an account | [The paper check](consumer-compute-guide.md#check-a-claim-on-paper) or a local copy of the study | The claim is about recorded results |
| A short notebook session | [Colab or Kaggle](consumer-compute-guide.md#google-colab), or an institutional teaching notebook | Actual accelerator, limits, preemption and export |
| An accelerator for your own code | [Hardware access](#hardware-access) or [research allocations](#research-allocations) | Device, memory, compatible software, queue and enforceable bill |
| Support for a public project | [Open source and maintainers](#open-source-and-maintainers) | Whether support covers your actual work and who holds the benefit |
| A model's answers through an API | [Hosted inference](#hosted-inference) | Model version, allowed inputs, access to scores, rate limits and cost |
| A demonstration for other people | [Demos and teaching](#demos-and-teaching) | Public visibility, who pays for visitors and how to stop it |
| General cloud credits | [Cloud programs](#cloud-programs) | Covered services, device quota, expiry and conversion to paid usage |

**No institutional affiliation?** Start with the local exercise, an eligible notebook, a small hosted inference allowance, [AMD hardware](#hardware-access) or [Modal for Builders](https://modal.com/builders). For a time-limited open-research call, see [Templar Community Grants](https://www.tplr.ai/grants) (**15 January 2027 deadline**). Maintainers can also check the open-source routes below. Only claim an affiliation or maintainer role you hold.

This is a selected directory. An application link means the provider described a route when checked. Acceptance, remaining funds, country coverage, support for your institution and hardware availability can change independently. Prices and credit amounts are in USD. No account, application or quota was tested. [Check data permissions](consumer-compute-guide.md#decide-what-to-share) before using any service or disclosing your project in an application.

## Hardware access

Ask your institution's research computing office whether you can join an existing allocation or use a short test queue. Ask which data classifications are allowed, how to request an interactive job, how GPU memory is assigned and when scratch files expire. Use the scheduler and keep computation off shared login machines unless explicitly permitted.

| Route | Who can try | Practical checks |
|---|---|---|
| [AMD Developer Cloud](https://www.amd.com/en/developer/resources/cloud-access/amd-developer-cloud.html) | The FAQ includes independent developers and open-source contributors. [Join the AMD AI Developer Program](https://www.amd.com/en/registration/ai-dev-program-sign-up-form.html) and select Instinct Developer Cloud in the [credit chooser](https://developer.amd.com/cloud-credit/). Describe a specific job. | Eligible applicants can receive an initial $100 for MI300X GPUs. The FAQ counts 30 days from deposit. The chooser counts from activation. Confirm the actual expiry in the award and account. Check ROCm compatibility. Attached volumes, object storage and backups are excluded. Powered-off instances still bill. Export first, then destroy only your disposable instance. A payment method can be charged after credits run out. Without one you risk losing data. |
| [Modal for Builders](https://modal.com/builders) | Individuals with a specific AI project can apply for compute including GPUs. Give a workload estimate and a planned demo or report. | A small number are selected. The stated typical range is $1,000–$5,000, sometimes staged. Verify award terms and [net spend limits](https://modal.com/docs/guide/budgets). |
| [Templar Community Grants](https://www.tplr.ai/grants) · **Apply by 15 January 2027** (checked 31 December 2026) | Independent researchers and small teams can propose a specific, unfunded project in LLM training or inference. [Apply here](https://www.tplr.ai/grants/apply); disclose related funding and explain its scope. Open findings, including negative results, are expected; awardees and projects are public. | Up to $20,000 in provider compute credits, not cash, covering eligible A100/H100 rentals and serverless endpoints. Review is rolling until the deadline. Confirm device capacity, covered services, expiry, geographic eligibility, card requirements and overage treatment in the award before launching. [GPU rental docs](https://docs.tplr.ai/cli/gpu-rentals). |
| [Modal for Academics](https://modal.com/academics) | Graduate students, postdocs or professors in academic labs targeting selected conferences. | A payment method is required. Check the conference list and expiry when results are finalized. Credits cannot cover plan subscription fees. Protect against paid continuation. |
| [Google TPU Research Cloud](https://sites.research.google/trc/faq/) | Open research worldwide, with no university sponsor required. The [interest form](https://forms.gle/uwWjUewyxZ5okL3W7) said **oversubscribed** when checked. Plan for possible future placement only. | A TPU is a different accelerator. Check software support. Temporary TPU VM quota leaves storage and networking on a billing-enabled project. Participants are expected to share results and give feedback. |

### Additional equipment and research grants

- [Lambda Research Grant](https://lambda.com/research) lists up to $5,000 in on-demand GPU cloud credits. Its [form](https://form.typeform.com/to/Wn8YWMIj) makes company and past publications optional. Describe GPU hours, milestones and a publishing plan. Check eligibility first. Standard launch [requires a card](https://docs.lambda.com/platform/setting-up-billing/) and a $10 preauthorization. [Credit balances](https://docs.lambda.com/platform/manage-billing/) can lag by a weekly billing cycle. [Filesystems](https://docs.lambda.com/platform/billing/) can bill even when unmounted.
- [Nebius Research Grants](https://nebius.com/nebius-research-grants) reviews proposals monthly and lists [mathematics and open software](https://nebius.science/stories/grant-priorities). Specify GPU Cloud in your costed proposal if you need a machine. The page invites academics and nonprofits, but the [terms](https://nebius.com/nebius-research-credits-program/terms-and-condiitions) restrict noncommercial use to the educational institution or PhD student. Resolve any mismatch in writing.
- [Intel Cloud Services](https://cloud.intel.com/docs/index.html) documents [registration with a corporate email](https://cloud.intel.com/docs/how_to_register.html) and [short hardware reservations](https://cloud.intel.com/docs/how_to_request.html) for development and testing. Confirm price and device supply first.
- The [NVIDIA Academic Grant Program](https://www.nvidia.com/en-us/industries/higher-education-research/academic-grant-program/) said it was closed to new applications. Look for a new call before budgeting around it.

**Can you publish the benchmark?** Check the agreement before planning an infrastructure comparison. The [Lambda platform guidelines](https://lambda.com/legal/terms-of-service) and [Nebius agreement, section 4.1.10](https://docs.nebius.com/legal/agreement) restrict benchmarking. Ask for permission if a restriction may apply.

## Open source and maintainers

An open repository can make it easy to show your work. Some programs ask for evidence of responsibility for a project that others rely on. A useful application links to the public license, releases, issues and your own maintenance work. Describe a specific task, the resources it needs and the public benefit. Check disclosure terms before submitting unpublished plans.

| Route | What is on offer | How to decide |
|---|---|---|
| [OpenAI Codex for Open Source](https://openai.com/form/codex-for-oss/) | The form advertises six months of ChatGPT Pro including Codex for selected maintainers. API credits are discretionary under the [terms](https://learn.chatgpt.com/docs/codex-for-oss-terms). | [Active maintainers](https://developers.openai.com/community/codex-for-oss) can apply on a rolling basis. Include a public profile, repository and evidence of usage or ecosystem importance. Keep any grant within its approved maintenance scope. |
| [OpenAI Codex open source fund](https://openai.com/form/codex-open-source-fund/) | The project form describes ongoing review and awards of **up to $25,000 in API credits** for Codex CLI and OpenAI models. | Explain how the project would use the API. Confirm current intake, expiry and any relationship to the maintainer offer. Do not add the two offers together in a budget. Neither supplies a GPU you can program. |
| [Claude for Open Source](https://claude.com/contact-sales/claude-for-oss) | The application advertises six months of Claude Ultra for selected contributors. | Read the [eligibility and renewal terms](https://www.anthropic.com/claude-for-oss-terms). They include a two-year GitHub account, public activity within 90 days, an OSI-approved license, and a qualifying contribution or impact case. Watch for extra usage and resumption of prior subscriptions. |
| [Nebius Builder Compute Grants](https://dev.nebius.com/builders-compute-grants) | Independent developers, open-source contributors and small teams in Europe can apply for compute. | Explain the resource need, intended open outputs and who benefits. The form requires an organization entry, so ask how to proceed if unaffiliated. No fixed award was listed. |
| [OSU Open Source Lab hosting](https://osuosl.org/services/hosting/) | Projects with an OSI-approved license that have outgrown free hosting can [request infrastructure](https://osuosl.org/services/hosting/request/) for code, tests or artifacts. | Describe actual community use and the limits of your current host. GPU requests follow a separate route. |
| [Oregon State University Open Source Lab](https://osuosl.org/services/powerdev/) | Open-source projects can request access to specialized test systems. Use the [OpenPOWER request](https://openpowerfoundation.org/hub/oregonstateuniversity/) for POWER9 with V100 GPUs. | Suitable for porting and testing if your software supports the POWER architecture and documented CUDA driver. Confirm capacity, cost and operating system before committing. |
| [Microsoft Azure credits for open source](https://opensource.microsoft.com/azure-credits/) | **Closed to direct applications** when checked. Microsoft describes support through existing product-team relationships. | Avoid budgeting against an old application link. The [Microsoft FOSS Fund](https://github.com/microsoft/foss-fund) describes employee or intern nominations for sponsorship, a different process. |

**AWS infrastructure for open source.** The [AWS Open Source Credits instructions](https://aws.amazon.com/blogs/opensource/aws-promotional-credits-open-source-projects/) link an application workbook. Prepare the repository, license and 12-month service estimate. The instructions require an active account, a payment method and no outstanding invoices. Confirm that the intake address and current credit rules still apply before sending account information. The public instructions were available. Email intake was untested.

## Research allocations

An allocation grants access on a particular system under its scheduling and data rules. An approved allocation may still involve a queue. Before applying, choose the resource with the software and device memory you need.

### United States

- [NSF ACCESS](https://allocations.access-ci.org/allocations-policy) distinguishes project leads from collaborators. Check eligibility, affiliation and matching organizational email for everyone. The lead generally must be a U.S.-based researcher or educator. Unaffiliated and self-employed applicants are excluded. Check the [request process](https://allocations.access-ci.org/) and how to exchange credits for service on the target system.
- [NAIRR](https://www.nsf.gov/focus-areas/artificial-intelligence/nairr) has AI-specific opportunities. Check the [allocation call](https://nairrpilot.org/opportunities/allocations) and read the individual entry in the [resource catalog](https://submit-nairr.xras.org/resources). Listings may be paused or carry a warning about new awards. Resolve any conflict with the program before relying on it.
- [CloudBank](https://www.cloudbank.org/request-access-commercial-cloud-resources) connects eligible U.S. applicants through ACCESS or NAIRR to commercial clouds including Azure, AWS, Google Cloud and IBM Cloud. Consider it for modest [model inference](https://www.cloudbank.org/training/llm) or testing. GPU-intensive and large-scale workloads belong on other systems. Include a cost estimate and [shut down before credits run out](https://www.cloudbank.org/aup).

### Europe

[EuroHPC AI Factories](https://www.eurohpc-ju.europa.eu/ai-factories/ai-factories-access-modes_en) has an AI for Science and Collaborative EU projects route primarily for eligible publicly funded work. Industrial innovation has different access modes. Check the [current calls](https://www.eurohpc-ju.europa.eu/ai-factories/ai-factories-access-calls_en), participating countries, funding and dissemination rules.

For a short code test, try [Development Access](https://www.eurohpc-ju.europa.eu/eurohpc-ju-call-proposals-development-access_en). For a large training run, check the [AI for Science call](https://www.eurohpc-ju.europa.eu/eurohpc-ju-call-proposals-ai-science-and-collaborative-eu-projects_en) for eligible institutions, the next review date and minimum node-hours on one system. The linked terms limit inference to 10% of the allocation. Include the current project plan, ethics assessment and reporting arrangements.

### Other national routes

| Region | First action | Limits to check |
|---|---|---|
| Australia | Ask your institution's scheme manager for [NCI access](https://nci.org.au/users/accessing-nci-resources) to Gadi. Request to join an approved project in [MyNCI](https://my.nci.org.au/). | Check GPU access, institutional share and price with NCI if outside a partner scheme. |
| Brazil | For a small pilot, ask a [Santos Dumont ambassador](https://sdumont.lncc.br/embaixador.php) about internal calls. For larger studies, eligible researchers at Brazilian institutions can use the [SINAPAD call and template](https://sdumont.lncc.br/call.php?pg=call). | Standard requests start at 750,000 allocation units. [GPU queues](https://sdumont.lncc.br/alloc.php?pg=alloc) consume units at a higher rate. |
| Canada | A [registered](https://docs.alliancecan.ca/wiki/Apply_for_a_CCDB_account) faculty sponsor at an eligible institution can bring collaborators onto a project. Check [Alliance Rapid Access](https://docs.alliancecan.ca/wiki/Rapid_Access_Service) separately for each cluster. | Low priority and spare capacity. Check the [service notice](https://status.alliancecan.ca/view_incident?incident=1831) covering restrictions through 4 January 2027. |
| India | [IndiaAI Compute](https://compute.indiaai.gov.in/) accepts costed requests from the 1st to 25th of each month. The [policy](https://compute.indiaai.gov.in/files/end-user-policy.pdf) includes qualifying independent researchers but asks for an organization email. Confirm how to qualify. | Paid service. [Calculate the full bill](https://compute.indiaai.gov.in/indiaaipricecalculator) including unused reservations and taxes. Get any subsidy and its expiry in writing. Published caps differ. |
| United Kingdom | [AIRR Gateway](https://www.ukri.org/opportunity/access-to-isambard-ai-and-zenith-airr-supercomputers-gateway-route/) offers qualifying UK teams up to 10,000 GPU hours over three months for projects including first experiments. | Check organization and contract requirements. The application portal announced downtime until 5 January 2027. Check [service status](https://docs.isambard.ac.uk/service-status/) and use **How to apply** on the Gateway page. |

## Cloud programs

A cloud credit pays for **eligible charges**. A quota authorizes use of a resource type up to a limit. Available capacity determines whether it can actually start. Check all three for the same account, subscription, region and machine family.

### Microsoft Azure

- [Azure free account](https://azure.microsoft.com/en-us/pricing/purchase-options/azure-account) lists a one-time $200 over up to 30 days for eligible new customers. It requires a phone and qualifying card. Check which services stop at expiry and decline an unapproved upgrade.
- [Azure for Students](https://azure.microsoft.com/en-us/pricing/offers/ms-azr-0170p/) lists $100 for 12 months without a credit card for eligible full-time students aged 18 or over at accredited two- or four-year degree-granting institutions. [Verify through your institution](https://azure.microsoft.com/en-us/free/students/). Restrict use to the permitted educational and noncommercial purposes. The offer says raising quotas requires a paid upgrade. [Azure Machine Learning](https://learn.microsoft.com/en-us/azure/machine-learning/how-to-manage-quotas?view=azureml-api-2) lists zero default GPU cores. Check before designing a GPU project around a student grant.
- [Microsoft for Nonprofits](https://www.microsoft.com/en-us/nonprofits/faq) describes an annual $2,000 Azure credit for eligible organizations. Ask the organization's administrator to [check local eligibility](https://www.microsoft.com/en-us/nonprofits/eligibility). Universities and schools are excluded. A card is required for excess usage, renewal is separate and unused credit does not roll over.
- [Microsoft for Startups](https://learn.microsoft.com/en-us/startups/microsoft-for-startups/program-faqs) is for qualifying startups building a product. The no-referral route has stages tied to account and business verification. Check the awarded amount, expiry and automatic paid transition.
- An [Azure Sponsorship](https://azure.microsoft.com/en-us/pricing/offers/ms-azr-0036p/) is invitation-only. Under the default terms it converts to pay-as-you-go at the earlier of the usage cap or end date. Verify the actual written offer. [Open-source project grants](#open-source-and-maintainers) have their own intake rules.

For an Azure VM check [regional and machine-family quotas](https://learn.microsoft.com/en-us/azure/virtual-machines/quotas). A [stopped but allocated machine](https://learn.microsoft.com/en-us/azure/virtual-machines/states-billing) can still bill. Deallocation can leave separate disk and network costs.

### Google Cloud

- [Research credits](https://edu.google.com/programs/credits/research/) can support noncommercial research including evaluation and open-source development. Check the [eligible roles and countries](https://support.google.com/google-cloud-higher-ed/answer/10324705?hl=en) and [award terms](https://support.google.com/google-cloud-higher-ed/answer/10723679?hl=en). Eligible faculty and postdocs can request up to $5,000, PhD students up to $1,000. Prepare a proposal, cost estimate and approved billing account for the [application](https://support.google.com/google-cloud-higher-ed/answer/10724468?hl=en). Check the [activation deadline](https://support.google.com/google-cloud-higher-ed/answer/11448439?hl=en). [Credits are not retroactive](https://support.google.com/google-cloud-higher-ed/answer/10724373?hl=en).
- [Teaching credits](https://edu.google.com/programs/credits/teaching/) are a separate instructor-led route for a course. [GPUs are disabled by default](https://support.google.com/google-cloud-higher-ed/answer/10324788?hl=en). The ordinary [Google Cloud Free Trial](https://cloud.google.com/free/docs/free-cloud-features) cannot add GPUs to virtual machines or request higher quotas.

Before a run, open [Billing → Credits](https://docs.cloud.google.com/billing/docs/how-to/resolve-issues#view-promo-credits) and check status, scope, dates and remaining value. Check [regional and global GPU quotas](https://docs.cloud.google.com/compute/resource-usage#gpu_quota). Verify the payer for uncovered usage. [Spend caps](https://docs.cloud.google.com/billing/docs/how-to/budgets-spend-caps) can leave persistent resources billing. Investigate a separate [VM time limit](https://docs.cloud.google.com/compute/docs/instances/limit-vm-runtime) and check storage afterward.

### Amazon Web Services

- [AWS Cloud Credit for Research](https://aws.amazon.com/government-education/research-and-technical-computing/cloud-credit-for-research/faqs/) supports bounded projects such as an evaluation or development of research tools. Full-time faculty, full-time research staff and enrolled graduate researchers at accredited research institutions can apply. Student requests are capped at $5,000. The FAQ excludes Greater China and requires an institutional email.
- The [application](https://pages.awscloud.com/aws-cloud-credit-for-research.html) describes rolling review and says Free Tier accounts are ineligible for promotional credits. Identify an authorized billing owner, include the exact services and sharing plan, and allow for a smaller award. Check [EC2 quotas](https://docs.aws.amazon.com/ec2/latest/instancetypes/ec2-instance-quotas.html) in the target region. Some accelerator families start at zero.
- Older tutorials recommend [SageMaker Studio Lab](https://docs.aws.amazon.com/sagemaker/latest/dg/studio-lab-availability-change.html). AWS says it is closed to new customers. Check the pricing of any suggested replacement independently.

## Hosted inference

An *application programming interface* (API) lets your program send a request and receive a response. For an experiment like the one in the [main guide](consumer-compute-guide.md#design-a-small-study), check whether you can get the exact two token scores. A generated answer alone cannot recover their probabilities. Record the model identifier, time, request settings, failures and any version change during the experiment.

| Route | What to ask for | Limits that matter |
|---|---|---|
| [OpenAI Researcher Access Program](https://openai.com/form/researcher-access-program/) | Up to $1,000 in API credits for studying responsible deployment, risk mitigation or societal impacts. Applications are reviewed quarterly. | The [eligibility FAQ](https://help.openai.com/en/articles/10139500-researcher-access-program-faq) requires an active affiliation with an academic or research organization or a nonprofit conducting research, and a supported country. Use the correct organization. Check expiry, including the shorter period in Japan, and any separate rate-limit approval. |
| [Anthropic AI for Science](https://support.claude.com/en/articles/11199177-anthropic-s-ai-for-science-program) | Up to $20,000 in API credits for six months for selected high-priority science projects at academic and nonprofit research institutions. | Read the topic list and use the linked application. Explain how the model contributes to a testable scientific question. |
| [Anthropic External Researcher Access](https://support.claude.com/en/articles/9125743-what-is-the-external-researcher-access-program) | Typically $1,000 in API credits for accepted priority safety and alignment work. | Use the research form, specify your account and keep the proposal nonconfidential. Both Anthropic programs describe monthly review and access to standard API models. |
| [Cloudflare Workers AI](https://developers.cloudflare.com/workers-ai/platform/pricing/) | For supported models, Workers Free includes 10,000 Neurons each day. A Neuron is the provider's usage unit. Estimate consumption for your chosen model. | Some models require a paid billing method. Workers Paid charges over the allowance. Check [data handling](https://developers.cloudflare.com/workers-ai/platform/data-usage/) including any intermediary or third party. |
| [Hugging Face Inference Providers](https://huggingface.co/docs/inference-providers/pricing) | A gateway to different model providers. Its table lists no included monthly inference credits for free users. | Check the billing account, chosen provider and [privacy terms](https://huggingface.co/docs/inference-providers/security). A separate ZeroGPU demo quota does not pay for these requests. |

**Budget for the question.** For 50 pairs with two prompts each, cap the job at 100 requests including any failed attempts. If each has at most 200 billed input tokens and 20 billed output tokens, budget for 20,000 input and 2,000 output tokens. Multiply each by its own price per million divided by a million. Include any additional billable reasoning, tool, cache or minimum charges. If a call fails and no retries were allowed, keep the failure. A capped run can still be incomplete.

Check rate and spend controls before issuing any request. [OpenAI's spend limits](https://developers.openai.com/api/docs/guides/spend-limits), for example, distinguish alerts from hard limits and warn that enforcement can lag. Leave headroom and bound request count and concurrency. If you need a guaranteed zero bill and cannot establish one, stay local.

**Other entry points.** The [Gemini API](https://aistudio.google.com/docs/billing) has a limited free tier for selected models. Check age, region and [data-use terms](https://aistudio.google.com/docs/terms) before sending anything. Stick to approved public or synthetic inputs. [GitHub Models](https://docs.github.com/en/github-models/about-github-models) retired on 30 July 2026. Its old URLs may still resolve even though the inference service is gone.

## Demos and teaching

- **Show the evidence first.** A downloadable HTML file or a [static Hugging Face Space](https://huggingface.co/docs/hub/en/spaces-overview) can teach a result without running inference for every visitor. Remove private inputs, secrets and restricted outputs before sharing.
- **Serve a short demonstration.** [ZeroGPU](https://huggingface.co/docs/hub/en/spaces-zerogpu) gives visitors a daily allowance. Its documentation also lists hosting for up to two Gradio ZeroGPU Spaces for qualifying free personal accounts with verified email and age over 30 days. Check supported frameworks, duration, queue and tier. Some tiers can automatically use prepaid credits after the included quota.
- **Request a hardware upgrade.** For an existing demo, look in the Space's hardware settings for the [community GPU grant](https://huggingface.co/docs/hub/en/spaces-gpus). Check approval and any end date before enabling paid hardware. Upgraded Spaces can keep billing while idle. Set sleep controls and pause them when finished.
- **Learn to budget.** [AWS Educate](https://aws.amazon.com/education/awseducate/) offers guided EC2 and cost-estimation exercises with an email address and no card. At participating institutions an [AWS Academy](https://aws.amazon.com/training/awsacademy/) instructor can invite students into a Learner Lab. Check which resources the class actually permits.

### Research and coding tools

A seat can help with code review or a literature search. Before using it to analyze data, confirm that the data owner permits transfers to that service. Keep a human responsible for checking references and calculations.

- [Codex for Students](https://developers.openai.com/community/students) offers eligible students enrolled at a degree-granting university in the U.S. or Canada and living in one of those countries a one-time $100 credit for Codex. Check [verification and expiry](https://help.openai.com/en/articles/20001147-codex-credits-for-students-terms-of-service).
- [ChatGPT for Academic Researchers](https://help.openai.com/en/articles/20001406-chatgpt-for-academic-researchers) has offered limited rounds for eligible research faculty and postdocs, including mathematicians. Check the current window, recent publication requirements and remaining places.
- [Claude Team for scientists](https://claude.com/programs/team-plan-for-scientists) lists mathematics among eligible fields. The page warned of full enrollment in several fields. Lab leads should check the [payment and renewal terms](https://www.anthropic.com/legal/team-plan-for-scientists-terms).
- Check any [ChatGPT](https://developers.openai.com/api/docs/guides/chatgpt-api-credits) or [Claude](https://support.claude.com/en/articles/17154008-monthly-api-credits-for-max-ultra-and-team-plans) API benefits separately. Eligibility, activation, billing organization and expiry matter. A login by itself tells you nothing about a particular API bill.

## What to put in a request

A short application can make the calculation easy to challenge. State what you already checked, what is still impossible locally and the smallest allocation that would resolve it. Tailor your units to the program. A CPU core-hour, GPU-hour, service credit and million input tokens purchase different things.

**Example for a pilot allocation.** All rates and limits below are fictional. Replace them with your measured rate or label them as unmeasured assumptions.

> Does reversing the order of two printed options change which number a fixed model selects? I can audit existing results on a laptop, but the new prompt template requires model scores we do not have. I propose a fixed open-weight checkpoint and 60 generated number pairs, ten for debugging and fifty held back. I will compare both orders against the same arithmetic key and report all disagreements, including a result of zero. Missing scores make the planned comparison incomplete.
>
> I request one device for a single job. If a compatible device processes 120 prompts at two seconds per prompt, scoring takes four minutes. Allow six minutes for startup, two for saving and three for cleanup, **15 minutes or 0.25 GPU-hours in all**. I will stop if the load test fails or these limits cannot be enforced. I will record memory, device, time and actual charges. No personal data are needed. Subject to permission, I will release the generator, scoring rule and paired results, with credit to the checkpoint and method authors.

Before submission, add the actual device class and memory justification, software, quote including storage, applicant and account owner, project dates, licenses, sharing plan, prior work and required endorsements. Check minimum billing increments or scheduler rounding. If the estimate is too uncertain, request a smaller calibration job and leave the larger question open.

## Before accepting an award

1. Save the written terms for the specific benefit. Check region, products, start and expiry, publication or acknowledgment duties and whether unused balances expire. Use the correct project and account.
2. Confirm the quota, supported framework, expected wait and an independent shutdown mechanism. Agree with the payer on maximum gross consumption, credits used and cash exposure. [Test the decision without starting a machine](consumer-compute-guide.md#decide-whether-to-run).
3. Budget for setup, idle time, storage, transfer and failures. Check what happens when credits expire, including loss of data, automatic paid conversion and subscription renewal. Decline if the data terms or financial exposure are unacceptable.
4. [Record and close the job](consumer-compute-guide.md#run-and-recover-a-bounded-job). Retain the approved evidence, verify the release of resources and review the final bill. If no suitable award is available, [contribute a reproducibility note](consumer-compute-guide.md#write-a-research-note) on evidence that already exists.

**Keep this directory useful.** If an offer changes, record the program name, country, date, changed condition and official public URL. Check whether older recommendations or example costs depend on it. Share only the safe correction, with no account details, grant IDs, tokens, balances or personal screenshots.
