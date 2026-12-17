# Which legal probes can recover a missing distinction?

**Working draft under review · LocalSymmetry / Gnomon · 16 December 2026**

[Full paper](Gnomon-Legal-Probes.md) · [Allocation proof in Lean](Price.lean) · [Calculator](legal.py) · [Prior kernel theorem](../nonlinear-kernels/) · [Citation](CITATION.cff)

Compute the space of unresolved discrepancies. For a set of measurement families, count the dimensions that only those families can see. That count determines their joint reading budget once errors and erasures are allowed.

## Three starting points

| Research question | Start here | First check |
|---|---|---|
| iWSP and robust probes | Sections 1–2, [even30.json](even30.json), [demo.py](demo.py) | Recover the missing 26 moments after two arbitrary reading errors. The 38 base coefficients must already be trusted. |
| Edge reconstruction | Sections 3–4, [deck.py](deck.py) | Keep cards grouped by graph. At six vertices and six edges, a tree-presence bit splits the 21 columns into independent parts of sizes 14 and 7. |
| Code design and better.codes | Section 1, [legal.py](legal.py), [example.json](example.json) | Supply the actual admissible maps. Exhibit an invisible direction or match the allocation lower bound. A real-valued result alone gives no finite-alphabet score or submission. |

## Reproduce

From this directory run with Python 3.10 or newer, assertions enabled. The last two commands require NumPy. The other commands use the standard library and the scripts here.

~~~sh
python legal.py example.json
python test_legal.py
python verify.py
python deck.py
python demo.py
python margin.py
~~~

The [test plan](PLAN.md) records predictions. The [exact checks](verify.log) include all 27,405 four-row deletions. See [graph results](deck.log), [error trials](demo.log), [gain bounds](margin.log) and [calculator controls](test_legal.log). [SHA256SUMS](SHA256SUMS) covers the original paper, implementation and test outputs as stored in Git. Use the original line endings to check hashes.

The proof file uses the pinned mathlib checkout in the sibling [Lake project](../invisible-tensors/lakefile.toml). From the repository root run

~~~sh
cd preprints/invisible-tensors
lake update
lake exe cache get
lake env lean ../legal-probes/Price.lean
~~~

## Scope

Lean verifies the disjoint partition certificate for essential families, including supermodularity of the kernel dimensions and the pointwise deletion-cut arithmetic. See the [axiom report](price-check.log). Row selection, error correction and the graph arguments are written proofs with separate finite checks. The results leave the general edge reconstruction conjecture open.
