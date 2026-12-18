# How many measurements does a prompt need?

**Gnomon · 16 December 2026 · Research and implementation note**

**Required before adding a measurement.** Test whether the measurements you already have determine the requested answer on inputs the system can actually receive. If they do, build and test a decoder first. If they do not, keep the two legal inputs that prove the loss. If neither result is established, record the question as open.

## The admissible-input recovery check

Write down the admissible objects $\mathcal A$, the retained readings $M$, the allowed late prompts $q$ and the required answer $T(x,q)$. Include all side information the decoder receives, such as length, masks and known totals. State which guarantees are enforced. A regularity seen in a sample is a hypothesis.

**The test.** For each observation $y$, take the set of possible inputs $F_y=\{x\in\mathcal A:M(x)=y\}$. Exact recovery as a function of the readings is possible precisely when

$$
x,x'\in F_y\quad\Longrightarrow\quad T(x,q)=T(x',q)\quad\text{for every allowed }q.
$$

Necessity follows because the decoder sees the same data. For sufficiency assign the common answer to each reachable observation. The remaining engineering question is whether the allowed operations can compute that function within budget. If several answers are acceptable, require at least one answer common to the whole set for each prompt. For bounded noise, group inputs that could produce the same reported reading within the error model. Check tolerances and reject unsupported inputs according to the contract.

| Outcome | Evidence to record | Next action |
|---|---|---|
| Recoverable | Derivation or complete enumeration on the declared support | Compile a decoder that receives only the retained data. Check precision, margins and cost against a direct reference. |
| Collision | Two admissible inputs, equal readings, one prompt requiring incompatible answers | If raw input is available, try changing the encoding at the same width. Then price any extra probe before pooling. Otherwise restrict the claim or use the agreed fallback. |
| Open | Scope searched, constraints used and a remaining gap | Test a smaller exact case or construct a harder pair. Keep proposed probes exploratory. |

For linear observations on **unrestricted real discrepancies**, the kernel and row span are effective first tests. With constrained inputs, intersect the invisible directions with actual differences $\mathcal A-\mathcal A$. A direction may be impossible for an integer count, a single graph or one legal layout. For probability laws, exhibit two admissible laws with equal readings. Ask only about distinctions that change a requested answer.

### Worked example — the same two readings can tell two different stories

For each word keep its count $n$ and its first moment $M$ with position weights $(0,1,2,3,3,\ldots)$. The desired profile records occupancy of the first three slots and the count in the remaining tail. Before normalization each of the first three entries is a bit. Thus $3n-M=3c_0+2c_1+c_2$. Only value three can represent two bit patterns, $100$ and $011$. Both are possible for a word only if $n\ge2$. Enforce that each occupied slot belongs to exactly one word.

**Decoder only.** In ABCA, A has count two and moment three. Its own readings leave two possibilities. B and C occur once each with moments one and two, fixing both middle slots. A must occupy the first slot and one tail slot. The joint constraints settle the prompt without a new reading.

**Witness.** ABBA and BAAB both give $(n,M)=(2,3)$ for A and B. The prompt “Which letter comes first?” separates them. A decoder using only these totals cannot always answer it. The prompt “How many As?” needs no repair.

**Same width, changed sensor.** If the input is still available, change only the first weight to $-1$. Then $3n-M'=4c_0+2c_1+c_2$ is an integer from zero to seven. Its three bits and $n$ give the whole requested profile. The circuit guide gives the six-hinge decoder. Changing the weight requires access to original positions, exact counts and enough numeric range. Tail order remains unknown.

**A real replay.** With sentence length and the original two readings, the slot constraints uniquely determined the capped profiles on all 500 TREC test questions. A fixed decoder followed by the full trained head reproduced 424 correct answers. The direct linear head on the two readings got 414. Prepending “please” cut the full model to 222. This was a hybrid experiment with a fitted head on a previously used split. It demonstrates why reconstruction, prediction and robustness need separate tests. The ABBA pair still rules out a universal guarantee. See Gnomon-iWSP-Benchmarks.md, sections 1 and 4.

### When to buy a probe

With three ternary sites encoded by mutually exclusive bit pairs, only 27 of 64 sign states are legal. The 38 even and singleton readings have rank 26 there. A single product $x_1x_3x_5$ detects the remaining signed ambiguity. On the unrestricted cube the same base misses 26 dimensions. For exact count data first ask which alternatives remain nonnegative integers. Of 160,000 ternary MNIST bins, 159,917 admitted just one count histogram. The other 83 required 88 extra bits in a fixed-length code per ambiguous bin, given the base readings, bin order and decoder. This counts the added payload alone.

For unrestricted coordinate masks the [complementary observation theorem](https://github.com/LocalSymmetry/gnomon-public/blob/ed90ad71dc1274fc8c862daad29dc3689eb89816/preprints/nonlinear-kernels/Complement.md) identifies the worst support. Check the access assumption before using an optimal mask. A mask defined on a raw layout or individual parent deck can require grouping that has already been discarded. Count multiplier families, scalar outputs, bits and computation separately.

## What changed with the nonlinear-kernel result

The note *What a nonlinear probe can see* by Gnomon identifies which functions a whole family of probes can represent. On six signs, unrestricted unbiased SiLU probes span 38 of 64 Walsh modes. All missing products have odd size three or five. Multiplying SiLU by the **same first input sign** on every extra probe can reach all of them. Section 4 leaves us to choose the 26 actual directions.

We now have finite weights, a proof for general dimension, and a fixed error-correcting circuit. The new result covers **arbitrary mixtures** of the missing modes. This uses exact old measurements and real-valued queries. The earlier twelve-sign experiment asks a different question about a single sparse mode from sign bits.

| Extra readings on six signs | What they buy | Recommendation |
|---:|---|---|
| **26** | Exact recovery of all 26 missing moments if clean | Use the linear inverse on a trusted instrument. |
| **28** | Minimum possible for one arbitrary wrong new reading | Use when each additional measurement is expensive. |
| **31** | One-error correction with all directions using the same absolute weight | Preferred first trial under noise. Three more readings buy a much better measured margin. |

The old 38 numbers are assumed known in the even and singleton basis. All counts are incremental. Every probe operates on the input **before** its expectation is taken. For unrestricted laws on the full six-sign cube, the original 38 alone cannot determine the other 26. A narrower input promise requires its own recovery check.

### The weights

Let $x\in\{-1,1\}^6$ and $a=\log(17/16)$. Each new measurement is the expectation of $x_1\operatorname{SiLU}(w\cdot x)$. For masks $q=0,\ldots,31$, put $w=6a(1,s_2,\ldots,s_6)$ where the low bit flips $s_2$ and the high bit flips $s_6$.

- For 26, omit masks 0, 3, 5, 25, 14 and 22.
- For 28, keep those 26 and append $a(1,-2,9,10,3,-6)$ and $a(2,-13,-8,3,-2,0)$.
- For 31, use every mask except zero. This is a separate bank.

All directions have Euclidean norm below one. Because $e^a=17/16$, the response at any integer multiple of a becomes rational after division by a. For the 28-row bank we checked all $\binom{28}{2}=378$ possible double deletions with exact fractions. Each leaves rank 26. An independent modular calculation agreed.

### Why two redundant readings can correct one error

Suppose a corrupted reading could have arisen from either of two different signals. Deleting their two suspected error locations would leave agreement everywhere. Every remaining 26-row system is invertible, so those signals must be identical. With only 27 readings, deleting two leaves at most 25 equations for 26 unknowns. Two indistinguishable histories can then be constructed by changing one coordinate of each. This argument allows a nonlinear decoder.

For general dimension $d\ge3$, let $N=2^{d-1}$ and $m=N-d$. After the trusted even and linear measurements, the exact number of additional real readings is $m+2e$ for up to $e$ arbitrary errors when free to choose directions. With one shared sign magnitude the one-error minimum is $N-1$.

The proof has three steps.

1. Multiplying by the first sign toggles that sign in each Walsh monomial. The missing odd products become even products. Dropping coordinate one indexes them by subsets of the last $d-1$ coordinates of size at least two. For every positive scale the corresponding even SiLU gains are nonzero. The proof uses the even part $z\tanh z$ at input $2z$, with logarithmic derivatives of polynomial approximations to $\cosh z$ giving a sum of terms of one strict Walsh sign.
2. After subtracting known contributions the sign bank is a Walsh matrix with the constant and linear columns removed, times nonzero column gains. Its check rows are the constant and the $d-1$ signs. Deleting the all-positive direction and the single flips leaves an invertible system. The full bank has distance four since three cube vertices cannot lie on a line and any parallelogram gives a four-term relation. Puncturing one direction keeps distance at least three. For the converse, divide the cube into parallel edges. Any two form a parallelogram, so the two smallest edge query totals must sum to at least three, forcing $N-1$ readings even with repetitions.
3. With free directions the analytic response can avoid any finite union of proper hyperplanes. Append rows so that every $m$ remain independent. Adding $2e$ rows then corrects $e$ errors and the same deletion bound proves optimality. A terminating exact search can use grids $\log(1+1/n)k$ with integer $k$ of norm at most $n$. Their union is dense in the unit ball and each row becomes rational after rescaling.

### A correction circuit that can be written directly in weights

Let $y=At+\alpha e_i$ be the new readings after subtracting known terms. Choose a check matrix $C$ with $CA=0$. Its columns $h_i$ are nonzero and pairwise nonparallel. The vector $s=Cy$ is zero or lies on exactly one of these lines.

Choose $p_i$ linear with $p_i(h_i)=1$ and set $T_i s=s-h_i p_i(s)$. Pick $L_i$ strictly larger than every $|p_i(h_j)|/\|T_i h_j\|_1$ for $j\ne i$. Compute

$$r_i(s)=[p_i(s)-L_i\|T_i s\|_1]_+-[-p_i(s)-L_i\|T_i s\|_1]_+.$$

On line i the result is precisely the signed error. On all other lines it vanishes. Subtract this vector from y and apply a frozen left inverse. Absolute values take one ReLU stage and the two signed hinges take another. This applies to any linear measurement system with a full check matrix and distance at least three. It needs no fitting or location search at inference.

### What the numerical checks actually show

The two banks recovered every tested coefficient vector in float64 with maximum absolute error below $5\cdot10^{-12}$ for one unit error of either sign. Each location was tested on 26 individual modes and 12 dense mixtures.

| Design | Fixed circuit cases per precision | Worst float32 coefficient error | With additional perturbations up to $10^{-6}$ per reading |
|---|---:|---:|---:|
| 28 | 2,128 | 0.0010431 | 0.01578 |
| 31 | 2,356 | 0.0000876 | 0.000752 |

The **worst reciprocal minimum singular value** over double deletions dropped from 17,533 to 218.5, about 80-fold. This compares two particular measurement matrices. It controls a least-squares deletion decoder, and does not promise an 80-fold reduction for the fixed circuit. The latter has 112 or 310 scalar hinges with affine skips. It trades computation for stability. The additional perturbations were seeded numerical tests, not worst-case bounds. Neither design covers two arbitrary corruptions, unknown old-measurement errors or estimation from a small sample.

## Two independent uses of the same design rule

**One coloring.** With nine items and three colors, the number of matching pairs confuses 441 with 522, and 621 with 540. The one bit “does a singleton exist?” repairs both ties and therefore supports every prompt on the 12 occupancy profiles. It is also necessary to add at least one bit. For equality row counts $d_i$ including self, the bit is $1-[1-\sum_i[2-d_i]_+]_+$. The ordered keys $2P+b$ need ten interior hinge knots to interpolate arbitrary values. The tested fixed triple-count circuit uses 20 scalar ReLUs after the equality matrix. The direct row polynomial reference uses 63 and also handles unrestricted colors. Both got all 19,683 colorings right. Pairs alone topped out at 17,037. No timing claim follows.

The automatic search found a shared bit for all 101 three-color profiles of sizes 1–12 when size is supplied. Keep whether a class has size 1 or 6. It fails on the next size, where 850 and 922 both give 38 pairs. At 24 items, (13,11,0), (15,8,1), (16,5,3) all give 133 pairs. No one-bit method can distinguish all three.

**A distribution over layouts.** On the two archived layout models restricted to scores 137–140, order two or three needs two additional scalar expectations to answer every score prompt. Order four needs one, order five needs none. Full distribution recovery takes orders eight and seven. The new compiler emits exact formulas using existing marginals and chosen hinges. The full-law answer would have prescribed too many observations for this task.

For bounded score-only channels with the exact old pair marginals, two centered hinges have inverse gain 6. Recombining the same hinges into the score tables $(1,-1,-1,1)$ and $(1,-1,1,-1)$ reduces it to $5/4$. That is optimal for coordinatewise error up to $1/5$ and arbitrary prompts in $[-1,1]^4$. This calculation requires the support guarantee. Lower scores can look identical to valid scores through the ten selected digits. The separate full-input guard rejected all 44,056 violations.

## Required iWSP design record

1. **Specify the observation contract.** Say whether there is one input or an aggregate over inputs, what is already trusted, which gates can run before pooling, and which law or support restrictions are guaranteed.
2. **Test admissible-input recovery.** Record the target, admissible support, retained data and outcome (recoverable, collision or open). Attach the decoder and its scope, a legal witness pair and separating prompt, or the unresolved case. Run this check before proposing additional readings.
3. **Choose the least expensive legal implementation.** Compare a decoder using the existing readings, any permitted same-width re-encoding, and additional channels only for unresolved needs. State whether each option needs raw inputs. A runtime or precision limit can justify extra measurements even when information is sufficient. Document that tradeoff.
4. **Budget for noise separately.** Test every critical omission, the minimum singular value, numerical precision and violations of the input promise. Freeze the probe weights, then vary the prompt.
5. **Report the costs and controls.** Count raw observations, multiplier families, pooled scalars, bits and nonlinear operations separately. Compare with the current decoder, a simple invariant baseline and a direct reference. Report recovery errors, changes in task decisions and behavior under a promised nuisance change. Include the prompt readout. A real-valued prompt applied to continuously varying moments uses a numeric dot product unless the runtime quantizes or approximates it.

Gnomon-iWSP-Probes.zip contains the original six-sign example and frozen arrays. Gnomon-iWSP-Benchmarks.zip contains the separate integer decoders, finite fixtures and hybrid replay scripts. These are private mathematical and software checks. This update makes no new Lean, priority or production claim.
