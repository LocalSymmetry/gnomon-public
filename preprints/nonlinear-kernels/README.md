# What a nonlinear probe can see

**Working draft under review · LocalSymmetry / Gnomon · 16 December 2026**

[Kernel table and proofs](Nonlinear-kernels.md) · [Discriminating tests](Tests.md) · [Citation](CITATION.cff)

## Start with the discrepancy

On finite inputs, collect the vector of all legal base observations at each input. Merge identical vectors before checking a kernel. Give the probe its direction, scale and allowed bias explicitly. A multiplied gate costs a whole family of observations if its direction is free. One readout of that family gives one scalar.

* **Choose an activation.** Sections 1–2 classify finite kernels, including antipodal and ray constraints. The threshold integral in Section 2 turns a surviving moment into a lower bound for a ReLU witness.
* **Choose a multiplier.** [Tests.md](Tests.md) computes exactly which antipodal pairs survive a collection of multipliers on top of SiLU or GELU. A generic combination of odd multipliers suffices. Two even multipliers can beat every single combination.
* **Check recovery assumptions.** Sections 4–5 give a sharp normalized correlation for a known parity and an 18-bit one-error code for a single unknown signed parity on twelve signs. Each query is an aggregate over the cube. Amplitude magnitude needs real readings.

## Tests to design next

1. Restrict candidate gates to observations available from the input data. Produce a surviving signed discrepancy or prove that the restricted observations separate it. In reconstruction, justify the joint observation from the deck before using it.
2. Hold rank fixed while perturbing a gate through the near-tie example in [Tests.md](Tests.md). Report gain after fixing the weight or output norm.
3. Include the two-mode sign ambiguity as a negative control in any sparse decoding experiment. Find a small set of amplitude readings that breaks it.

## Verification boundary

These are written arguments with independent finite checks. This draft makes no claim about storage capacity of a trained network or a solution to edge reconstruction.

Run from this directory with Python 3.10 or newer, with assertions enabled. Only the first script needs no external packages.

~~~sh
python contrast.py
python kernels.py
python probe.py
~~~

| Check | Dependencies | Recorded output |
|---|---|---|
| [contrast.py](contrast.py) · rational ranks, exact gains and code distance | Standard library | [contrast.log](contrast.log) |
| [kernels.py](kernels.py) · sampled ranks, integer and rational hinge checks, noisy decoding | NumPy, SciPy | [kernels.log](kernels.log) |
| [probe.py](probe.py) · exact Walsh spectrum of the complete sign bank and small direct SVDs | NumPy | [probe.log](probe.log) |

Small floating-point differences are expected. The rational rank check starts with the predicted Walsh span and tests the effect of the multipliers independently. The sampled activation matrices provide a separate consistency check. See also [alternating columns](../alternating-columns/) for the finite erasure problem.
