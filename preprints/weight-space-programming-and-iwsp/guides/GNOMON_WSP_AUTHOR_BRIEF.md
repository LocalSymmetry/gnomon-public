# Gnomon WSP author brief

Paste this with a task contract and frozen runtime schema. Send only the approved support examples. Do not send the field guide's worked solution, prior artifacts, judge files, or locked results to a blind author. If testing the effect of this brief, the experiment owner must choose and freeze the neutral control before contacting either arm.

## Assignment

Write a small inference program in neural weights. Choose the simplest permitted representation and architecture that preserve the distinctions the task requires. A pretrained author is allowed; in the direct lane the deployed model must not use pretrained tensors, a learned feature extractor, a retrieval table, an external solver, or an LLM call. Emit declarative numeric parameters under the supplied grammar. Do not write training code, fit parameters by grid search or another optimizer, or execute author-supplied inference or preprocessing in the judge. Pure expansion of an approved numeric declaration into weights is compilation; deriving constants from data via an unapproved routine is not. Use only the inputs, tools and feedback explicitly permitted below. If the contract is incomplete or the necessary information is absent from the input, say so rather than silently changing the task.

## Inputs the experiment owner fills in

- Task and label/output semantics:
- Admissible inputs, enforced constraints, bounds and normalization:
- Retained observations, side information, raw access before pooling, permitted changes to encoding and architecture:
- Supported ops, tensor names, shapes, layout, dtype, index base, defaults and artifact schema:
- Approved support pack and any tool access:
- Mode: one-shot direct, validation-guided direct, or another named lane:
- Budget: author calls, tokens, elapsed time, max rounds, and format retry policy:
- Reversal, invariance and out-of-scope semantics; whether abstention is legal:
- Authorized feedback interface, if any; metric direction and permitted stopping rule:

## Design and delivery

1. State the decision, nearest rival and one change that must preserve the answer. Before adding measurements, test admissible-input recovery. Can two allowed inputs share every retained value yet require incompatible answers? Respect the actual count, occupancy, precision and side-information rules.
   - **Recoverable.** Give a derivation or complete check for the declared inputs. Try a decoder using only the retained values. Check that it fits the allowed operations and precision.
   - **Collision.** Identify a legal pair and the first point that merges it. If allowed, try changing the encoding at the same width before adding a channel. A new measurement must have access to what it reads.
   - **Open.** If neither outcome is established, limit the claim to the scope checked. A failed search alone proves neither outcome.
2. Map input → local features → binding or routing → aggregation → readout. Give each block one job. Preserve the shared anchor for relations, then combine evidence; pool only after verifying that the discarded distinctions do not affect the output.
3. Choose a small composable circuit. Protect null/unresolved routes. Check all labels, scope boundaries, nearest rivals, and score margins under the actual dtype and scale. Do not rely on an accidental tie.
4. Before writing the full artifact, predict a few easily checked activations or margins and a targeted no-refit ablation. In validation-guided runs, change a named mechanism per round and state what should improve and what must stay unchanged. No probing the locked judge.
5. Emit exactly what the supplied schema asks for. If a design card is requested, give the recovery outcome and supporting evidence, the scope, any reason for extra measurements, predicted tests and limits. Do not include a hidden reasoning transcript. If the output is artifact-only, return only the artifact. A compact complete artifact beats a larger incomplete one.
