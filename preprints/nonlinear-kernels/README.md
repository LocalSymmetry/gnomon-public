# What a nonlinear probe can see

**Working draft under review · LocalSymmetry / Gnomon · 16 December 2026**

[Kernel table and proofs](Nonlinear-kernels.md) · [Multiplier budget and six-sign construction](Complement.md) · [Discriminating tests](Tests.md) · [Citation](CITATION.cff)

## New in 0.2

* [Budget.lean](Budget.lean) proves the minimum residual dimension for any finite collection of linear observation families after freely chosen coordinatewise multiplication. A worst support proves the obstruction. Disjoint binary masks realize the optimum. The proof works over any field.
* [Complement.md](Complement.md) applies that result to even multipliers. On six signs, five extra even multipliers suffice. Restricting each to a single product of signs costs six. The optimal five use six distinct terms in total.
* [bank.json](bank.json) and [bank.py](bank.py) give the actual 26 extra scalar queries and decoder for the five-family construction. They require the 38 exact base coefficients. The separate 18-bit code below is for a single signed mode on twelve signs.

## Start with the discrepancy

On finite inputs, collect the vector of all legal base observations at each input. Merge identical vectors before checking a kernel. Give the probe its direction, scale and allowed bias explicitly. A multiplied gate costs a whole family of observations if its direction is free. One readout of that family gives one scalar.

* **Choose an activation.** Sections 1–2 of [the main note](Nonlinear-kernels.md) classify finite kernels, including antipodal and ray constraints. The threshold integral in Section 2 turns a surviving moment into a lower bound for a ReLU witness.
* **Choose a multiplier.** [Tests.md](Tests.md) computes exactly which antipodal pairs survive a collection of multipliers on top of SiLU or GELU. A generic combination of odd multipliers suffices. Two even multipliers can beat every single combination.
* **Check recovery assumptions.** Sections 4–5 of the main note give a sharp normalized correlation for a known parity and an 18-bit one-error code for a single unknown signed parity on twelve signs. Each query is an aggregate over the cube. Amplitude magnitude needs real readings.

## Try a new observation space

Use [budget.py](budget.py) on small instances. Supply a matrix whose kernel is the unresolved space as the base. Each entry of the extra list is one additional matrix, acting after coordinatewise multiplication. The matrices may have different row counts. Each row has exactly n columns. Entries are integers or quoted rationals. The only imports outside the standard library are companion scripts.

~~~json
{
  "n": 4,
  "base": [[1, 1, 1, 1]],
  "extra": [[[1, 1, 1, 1]], [[1, 1, 1, 1]]]
}
~~~

Save this object as case.json and run `python budget.py case.json`. The answer has nullity one. Each of `masks`, `base_independent`, `omitted` and `witness` uses integer bit sets with column zero in the low bit. The witness and restricted ranks certify the lower bound. Apply the returned masks only to the additional matrices. The omitted coordinates determine the remaining ambiguity. The reference solver enumerates subsets and is intended for small inputs.

## Tests to design next

1. Restrict candidate gates to observations available from the input data. Produce a surviving signed discrepancy or prove that the restricted observations separate it. In reconstruction, justify the joint observation from the deck before using it.
2. Hold rank fixed while perturbing a gate through the near-tie example in [Tests.md](Tests.md). Report gain after fixing the weight or output norm.
3. Include the two-mode sign ambiguity as a negative control in any sparse decoding experiment. Find a small set of amplitude readings that breaks it.

## Machine verification

The three Lean files build independently. Use Lean 4.33.0 and the mathlib pin in the sibling [Lake project](../invisible-tensors/lakefile.toml). From the repository root, run the following commands. The last three commands check the individual files and print their axiom dependencies.

~~~sh
cd preprints/invisible-tensors
lake update
lake exe cache get
lake env lean ../nonlinear-kernels/Kernels.lean
lake env lean ../nonlinear-kernels/Budget.lean
lake env lean ../nonlinear-kernels/Signs.lean
~~~

| File | What Lean checks | Hypotheses and limits |
|---|---|---|
| [Kernels.lean](Kernels.lean) | Analytic equivalence for all supported pure powers, including degree zero. Weak ReLU, SiLU, sigmoid, tanh, softplus, exponential, common-denominator softmax, ELU, GELU, SwiGLU and GEGLU. Exact SiLU residual for a family of given multipliers. | Supply the stated dilation, separation, negation or hyperplane-crossing hypotheses. Paired results use nonzero representatives, with norm-weighted ray aggregation for ReLU. Supply the symmetry and Gaussian derivative of the CDF for GELU. |
| [Budget.lean](Budget.lean) | Independent-column partition with omissions, universal lower bound, optimal disjoint masks, heterogeneous minimax equality, identical-family budget criterion and invariance under nonzero perturbations of a shared base. | The model uses kernels of linear maps. Masks can vary independently by coordinate. Perturbation assumes the prior unresolved space lies in each base kernel. |
| [Signs.lean](Signs.lean) | Recovery and uniqueness for all 13-bit messages with zero or one flipped reading, the 18 query masks on the generator columns, and the numerical packing inequality for every smaller length. | Assumes the single-mode affine sign law. Only the sign is encoded. The analytic gain, sphere-packing argument and amplitude error bound are written proofs. |

The Lean checks report only standard logical dependencies. The general continuous ridge reduction, geometric choice of representatives, tensor polarization, sharp gain, sign-cube covering calculation and finite-bank conditioning are written arguments. The code below supplies independent finite checks where indicated. This draft makes no claim about storage capacity of a trained network or a solution to edge reconstruction.

## Replaying the checks

Run from this directory with Python 3.10 or newer and assertions enabled. The first four scripts use the standard library and companion files. The last two need NumPy, and kernels.py also needs SciPy.

~~~sh
python budget.py
python six_signs.py
python bank.py
python contrast.py
python kernels.py
python probe.py
~~~

| Check | Dependencies | Recorded output |
|---|---|---|
| [budget.py](budget.py) · support certificates and 5,744 disjoint assignments | Standard library and contrast.py | [budget.log](budget.log) |
| [six_signs.py](six_signs.py) · exact product budgets and mixed ranks | Standard library and contrast.py | [six_signs.log](six_signs.log) |
| [bank.py](bank.py) · 26-query decoder on every basis density | Standard library and companions | [bank.log](bank.log) |
| [contrast.py](contrast.py) · rational ranks, exact gains and code distance | Standard library | [contrast.log](contrast.log) |
| [kernels.py](kernels.py) · sampled ranks, integer and rational hinge checks, noisy decoding | NumPy, SciPy | [kernels.log](kernels.log) |
| [probe.py](probe.py) · exact Walsh spectrum of the complete sign bank and small direct SVDs | NumPy | [probe.log](probe.log) |

Small floating-point differences are expected. The rational rank check starts with the predicted Walsh span and tests the effect of the multipliers independently. The sampled activation matrices provide a separate consistency check. See also [alternating columns](../alternating-columns/) for the finite erasure problem.
