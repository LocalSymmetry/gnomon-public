# Gnomon

**A public record of machine-checked mathematical results, with the statement, source and credit kept together.** We contribute as [LocalSymmetry](https://github.com/LocalSymmetry).

[Download the HTML explainer](https://raw.githubusercontent.com/LocalSymmetry/gnomon-public/main/docs/gnomon.html) · [The Elements of Gnomon (Unified Treatise & Guide)](ELEMENTS_OF_GNOMON.md) · [Novelty & Prior-Art Charter](NOVELTY_AND_PRIOR_ART.md) · [P vs NP proof archive](results/p-vs-np/) · [Left to Solve filings](results/left-to-solve/) · [Official P vs NP profile](https://pequalnp.com/a/LocalSymmetry)

The deck is a self-contained HTML file. Save it and open it in a browser; use the arrow keys or on-screen controls. It includes an interactive circuit you can evaluate one input at a time.

## Research preprints

[Odd-characteristic point–flat dual code distance, the two-sign theorem, and cylinder lift R2.H1](preprints/odd-characteristic-plane-distance/) · 18 December 2026. **Working draft under review.** **End-to-end Lean 4.33.0 + Mathlib formalization (`6,675` lines across `TwoSignsCore/Geometry/Syzygy/Distance.lean`, zero `sorryAx`, `[propext, Classical.choice, Quot.sound]`)** of the unconditional minimum weight $d(\mathcal{C}_1(2, q)^\perp) = 2q - (q - p)/(p - 1)$ for every odd prime power $q = p^e$ (`plane_dual_min_weight_lower_bound`, `plane_dual_min_weight_exact`) and the two-symbol theorem at $q \ge p^2$ (`plane_dual_two_symbols`), paired with independently refereed written proofs of the global $p$-power equality vector and collinearity for prime $e$ or $e = 4$ (`TwoSigns.md` Part B §§4–5) and all-dimensions point–$t$-flat distance $q^{n-t-1}(2q - h)$ in $\mathrm{PG}(n, q)$ and $\mathrm{AG}(n, q)$ (`AllFlats.md`), plus the Lean 4.33.0 proof of `OMA.solution : H1` for Adriaensen's Cylinder Conjecture reduction `R2`.

[Edge reconstruction for graphs with a single leaf](preprints/single-leaf-erc/) · 17 December 2026. **Working draft under review.** Complete pure Lean 4 (`v4.36.0`, zero Mathlib, 3,381 lines) end-to-end graph proof for isolated ordinary marks (`OrdinaryIsolatedMark.lean`), plus independently refereed written closures across the consecutive endpoint-degree strip $Q = A - 1$ and asymmetric tight diagonal, and the infinite $4n + 13$ bipartite shadow + two-leaf counterexample.

[Local forcing, semigroup structure, and a 60.6% Lean-verified exclusion cover for the two-player 3n ± 1 game](preprints/althofer-two-player-3n1/) · 17 December 2026. **Working draft under review.** Fifteen pure-`Init` Lean 4.36.0 modules (`199` `.lean` files, `27,858` disjoint certificates): mod-32 Grand Trichotomy, `60.61%` universal $\min(D)$-exclusion cover (`AlthoferSixtyCover`), `29.90%` unconditional multi-step forced descent, 100% High-$v_2$ Seam escape, global Escalator Reduction, and pure-`Nat` Althöfer–Terras exponential-decay theorem (`[propext, Quot.sound]`), plus companion notes on adaptive incoming-image trie contraction and Stochastic Collatz. Global $D = \emptyset$ remains open.

[Stable Dilworth probe budgets, saturated-core target distance, and constructive signal discovery](preprints/stable-dilworth-target-distance/) · 17 December 2026. **Working draft under review.** Axiom-free Lean 4.36.0 two-error recovery (`Recovery.lean`), Lean 4.33.0 superposition & Gale-dual theorems (`Superposition.lean`), exact finite-sample minimax optimality of the 1-trimmed midrange (`172/243` vs median `212/243`), sharp P vs. NP-Hardness dichotomy for $q_*(b; \ell)$ (`MAX-CUT` reduction vs. graphic min-cut $\lambda_G(a, b)$), equivariant legal-mask unification, EEG bipolar montage pilot (`120/120` edge-fault recovery with vertex-fault caveat), SwiGLU binding leap, unit-normalized gradient agreement, `SAFE` neural Pitman estimation, honest live GPT-2 falsification of single-anchor local `MMA`, and multi-anchor ridge `MMA` certificates.

[Switching reconstruction when 4 divides n: Lean Walsh-Hadamard kernels, mask geometry, and automorphism bounds](preprints/switching-reconstruction-4divn/) · 17 December 2026. **Working draft under review.** Lean 4.33.0 + Mathlib formalizations of Stanley's $4 \nmid n$ theorem (`Deck.lean`), the $4 \mid n$ reduction `R3.H2.R1`, and graded hypercube mask commutators (`SwitchingMasks.lean`, 28 theorems), paired with written $4 \mid n$ support, span, primitive ($n \ge 92$), pair-primitive ($n \ge 76$), and wreath ($b \ge 95$) lower bounds (explicitly crediting Stanley 1985, Ellingham 1996, and Niesink 2010 for $n = 8, 12$).

[Real-linear edge-deletion kernels, block orbit rigidity, and Box 2A operator closure](preprints/erc-real-kernels-and-box2a/) · 17 December 2026. **Working draft under review.** Pure Lean 4.36.0 formalizations of the block projector criterion (`BlocksCriterion.lean`, 3,450 lines), even-width orbit rigidity (`BlocksOrbitRigidity.lean`, 4,951 lines), boundary transfer, and cut certificates, paired with independently refereed written Box 2A zero-floor & polar-tensor theory, unconditional ERC for connected $\{r, r+1\}$-bidegreed Box 1 high cores (ambient $\ge 3$ consecutive degrees, strictly outside MEH 1987), common-joint-bidegree falsifiers (`N = 6,328 / 17,204`), Tutte/Petersen-chain obstructions, and an independent `Sym(V)`-free real-linear `(SPS)` engine.

[Cubic configurations over F_97, KoalaBear proximity-gap lemmas, cylinder reductions, and a GCT-199 refutation](preprints/f97-cubics-and-koalabear-lemmas/) · 17 December 2026. **Working draft under review.** Pure Lean 4.36.0 proofs of exact max 5 cubics over $\mathbb{F}_{97}$ (`Five.lean` `checkFive` axiom-free, `Count.lean`), cycle/clique-cover LP bounds (`121` vs `126.53`), standalone KoalaBear incidence/minor/`Box₅` lemmas and Wave-7 polynomial transport `Theorem A1` (crediting `better.codes` `69.93`, Jeronimo, BCPZZ, and Hertner `70.14`), Adriaensen Cylinder Conjecture reduction `R2` (see [odd-characteristic-plane-distance](preprints/odd-characteristic-plane-distance/) for `R2.H1` and the refereed distance theorem), and Lean-certified `L-gct-199` refutation ($\dim_{\mathbb{C}} L \le 4$ sharp).

[Which legal probes can recover a missing distinction?](preprints/legal-probes/) · 16 December 2026. **Working draft under review.** Exact scalar allocation for fixed measurement families, a protected six-sign bank, and graph deck readouts. Includes Lean proofs of the allocation theorem, the degree classification for a clique plus isolates in writing, and runnable checks.

[What a nonlinear probe can see](preprints/nonlinear-kernels/) · 16 December 2026. **Working draft under review.** Finite activation kernels, complementary multipliers and a one-error parity decoder, with exact counterexamples and replay code.

[Alternating tensor columns and the cost of excluding odd graph symmetries](preprints/alternating-columns/) · 16 December 2026. **Working draft under review.** Lean checks the blank-pair criterion, overlap and lifting lemmas. The written argument proposes a single-orbit bound and a conditional 1,486-vertex minimum in the movable-isolates matching branch. Includes replay commands and an import guide.

[Movable isolates and an alternating action on thirteen labels](preprints/movable-isolates/) · 16 December 2026. **Working draft under review.** A conditional tree classification and a degree-three matching argument force an exterior permutation group in one branch of edge reconstruction. Includes two Lean lemmas and finite checks.

[Invisible tensors and graph symmetries](preprints/invisible-tensors/) · 16 December 2026. **Research preprint under review.** Lean verifies the filtered tensor decomposition, exact support distance and terminal rank-one theorem. The written graph arguments distinguish signed deletion kernels from realizable orbit pairs and include seven reproducible finite checks.

[Three vertex-deletion types for a tree](preprints/three-vertex-types/) · 13 December 2026. **Proof candidate under review.** Lean verifies an exact three-type example, the six-vertex ambiguity and a two-card criterion of arbitrary order. The universal bound has a written proof candidate and finite checks through order 20.

[What a prompt can see](preprints/promptable-invariants/lab/) · 13 December 2026. **Research guide and interactive lab.** Includes worked tensor geometry tools, 17 proposed model tests, [anonymous sampling thresholds](preprints/promptable-invariants/moments/), reproducible checks and open questions.

[How much noise can an equality pattern survive?](preprints/promptable-invariants/) · 13 December 2026. **Proof candidate under review.** Minimum distance, a polynomial-time decoder and a sharp ReLU prompt dimension for indexed triple observations. Includes reproducible finite checks.

[Edge reconstruction at cycle rank three](preprints/edge-reconstruction-rank-three/) · 12 December 2026. **Proof candidate under review.** The paper includes a reproducible Python computation and selected Lean lemmas. The full theorem remains unverified.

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
