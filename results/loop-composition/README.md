# What comes back on the next pass?

[Read the illustrated note](paper/Composition.pdf) · [Run the interactive notebook](https://localsymmetry.github.io/hidden-information-book/labs/loop-returns.html) · [Chapter 18](https://localsymmetry.github.io/hidden-information-book/ch18.html#what-should-we-measure-on-each-pass) · [Research log](../../RESEARCH_LOG.md)

On the first pass, which token should we watch? If we keep only the colon before the answer, we even get the direction of the effect wrong.

![The first pass has both positive and negative contributions. All but the final position on the fourth pass have zero effect.](Hidden-Information-J-space.png)

These are retrospective measurements on [ByteDance/Ouro-1.4B at 574fa66](https://huggingface.co/ByteDance/Ouro-1.4B/tree/574fa66cb8bf5abdc979642d01cf2b79b16bfab1). We forced four passes through 24 shared blocks. Answer tokens ` A` and ` B` include a leading space and have IDs 330 and 389. A choice here compares these two logits. Full log loss counts all 49,152 tokens.

## Three questions with different answers

1. **What does a shared write do?** At the last down projection, a rank-one adapter adds $g_s u(v^\top x_{si})$ at token $i$ on pass $s$. Multiply the read $v^\top x_{si}$ by the directional derivative $u^\top\nabla_{y_{si}}F$ of the final score through the live computation. Sum over tokens for a pass and over passes for a tied gate. At all gates equal to one half the first pass contributes $+0.04350$ to the final margin derivative. Its last token contributes $-0.01507$. Treating the pulses as independent, then restoring feedback by triangular substitution, gives $0.65069258$ against the live tied result $0.65069264$. These are two ways to count the same paths.
2. **What must a loss comparison remember?** Run all four passes on every comparison. Enable writes in the sequence $0000,1000,1010,(1,0,1,1/2)$. Only the final readings enter the differences. For each pair, keep the signed changes together across the runs. This yields an exact finite comparison, even when the derivative changes along the path.
3. **What must a state predictor remember?** In a separate experiment we intervene on the last position after normalization, using two directions that independently change the A/B odds and answer mass. On 89 versus 91, restoring both readings at exits two and three to five displayed decimals leaves a final margin change from $-0.002681$ to $+0.000256$. Two of 1,024 paths flipped. To predict the complete linear response to arbitrary pulses, the minimum widths including the current pair were 2, 4, 4, 2 on all 256 stored tables. These widths depend on the observation task. They do not determine a LoRA rank.

## One key for all the runs

Present each comparison unchanged, with the numbers swapped, with the question reversed, and with both changes. Align by $\chi=(1,-1,-1,1)$. Repeat those signs when B prints first. Let $m=z_A-z_B$, $M=P_A+P_B$ and $\phi(m)=\log(2\cosh(m/2))$. The correct sign in view $i$ of group $g$ is $\tau_g\chi_i$, where the unknown orientation $\tau_g$ is fixed for all runs. Let $d_{jg}$ be the change in that group's mean aligned final margin at step $j$.

For conditional loss take $C$ to be the change in mean $\phi$. For full loss take the change in mean $\phi-\log M$. In both cases the remaining term is linear in the key by [Patrini et al., Table 1](https://proceedings.mlr.press/v48/patrini16.pdf#page=3). Add it across steps, then choose each group's worst orientation. The exact worst change in mean loss is

$$
W=C+\frac{1}{2G}\sum_g \left|\sum_j d_{jg}\right|.
$$

For 16 and 25 the three increments are $+0.008731,-0.002586,-0.005344$. A key that charges for the first gives credit for the next two. Taking a separate worst case at each step gives an upper bound. On the 32 fitting pairs it is positive for full loss. The exact worst change is negative.

| Full loss, millionths of a nat per view | Lower bound | Upper bound |
|---|---:|---:|
| Separate worst cases added | +74.26 | +74.43 |
| One key per group | −609.96 | −609.78 |

The interval bounds start from stored scalar histories. Even one flag suffices for this verdict. When the first increment is at least $1/400$ and the second at most $-1/400$, their cancellation reduces the upper bound by at least $1/(400G)$. At $G=32$ that is 78.125 millionths. This is memory for checking a sequence of measurements. Obtaining the measurements still costs four runs.

## A strong last-pass control

At a fixed incoming state use $q=P_A/M$ and $H=1/M$. Mixtures of complete probability vectors trace straight segments in these coordinates. The interpolation weights in the plot are proportional to answer mass. When $m$ moves strictly monotonically with nonzero derivative and $r_j=z_j-(z_A+z_B)/2$, differentiation gives

$$
\frac{H_{qq}q_m^2}{H}=\sum_j P_j\left(r_{j,mm}+r_{j,m}^2-\frac14\right).
$$

The answer terms vanish. On the 66 blocks of 128 stored inputs the enclosure for $|r_{j,mm}|+r_{j,m}^2$ is below 0.207901 for every outside row over the whole last-strength interval. Thus the curve is strictly concave. The endpoint mixture at an interior share has lower $H$ and gives more probability to both answers. This uses the final head on rounded incoming states. It leaves the continuously varying earlier writes unconstrained.

Fit the best mixture on the last-only path against clean. Now fit a mixture on the loop path against that stored last-only proposal. Switch the **entire group** only when the upper bound on the largest of four changes is negative. The four are the two mean losses for either orientation. Each view has its own mixture. The switch needs the whole group, both paths and two endpoint predictions per path.

| Pairs | Switched | Last only | Switch | Aligned clean average | Views |
|---|---:|---:|---:|---:|---:|
| Fitting | 17/32 | 98 | 98 | 124 | 128 |
| Reserve | 29/32 | 216 | 234 | 256 | 256 |
| Two digits, both print orders | 43/64 | 434 | 453 | 512 | 512 |
| Different wording | 0/16 | 100 | 100 | 128 | 128 |
| Three digits | 3/16 | 91 | 92 | 128 | 128 |

The average restores each view's sign after averaging the aligned clean margins, retains its original mass and leaves other tokens alone. Both mean losses weakly decrease for either orientation by convexity of $\phi$. Correctness still depends on the sign of the mean. The comparison gives no evidence of autonomous learning, cheaper inference or reliable transfer to new tasks.

## Is there room for a different winner?

For each aligned answer $k$ take the geometric mean $g_k$ of its conditional probabilities across the clean views of one group. Let $R=1-\sum_k g_k$. A common prediction $s$ protects the old mean conditional log loss on every key exactly when $s_k\ge g_k$ for all $k$. Equivalently $s=g+Ru$ for a probability vector $u$. This follows by comparing $-\log s_k$ with $-\log g_k$. The arithmetic mean bounds the geometric mean, so $R\ge0$.

Let $a$ index the unique largest component. A proposed challenger $b$ can strictly win exactly when $g_a-g_b<R$. This is an [interval dominance](https://arxiv.org/pdf/1807.01846v3#page=5) comparison. Giving all of $R$ to $b$ simultaneously maximizes its share and minimizes all the others. At equality it can only tie. Normalizing $g$ gives the [logarithmic pool](https://doi.org/10.1287/opre.2022.2414), which maximizes the minimum log-score gain. For two letters its log odds are the aligned mean margin.

On all 64 main pairs the larger geometric mean exceeded one half. The smallest $\log(2g_a)$ was above 0.026988. No other **common** winner could meet this per-pair guarantee against clean. Seven fitting pairs allowed a different winner. One of the seven needed it. The feasibility test uses no arithmetic answer labels. The earlier switch compared different predictions on each view to a fitted last-only reference.

## What if the edit also lowers answer mass?

On each view let $M_i$ and $M'_i$ denote total probability assigned to the answer set before and after the edit. Require both the original mean conditional and full log losses to be protected for every aligned key. Use a common conditional prediction $s$ after the edit and let

$$
Z=\sum_k g_k,\qquad
\rho=\min\left(1,\exp\left(\operatorname{mean}_i\log\frac{M'_i}{M_i}\right)\right).
$$

For answer $k$ the conditional change is $\log(g_k/s_k)$. Subtract the mean log mass ratio for the full change. The larger change is $\log(g_k/(\rho s_k))$. Thus a candidate passes exactly when $\rho s_k\ge g_k$ for all $k$. Some common prediction works exactly when $Z\le\rho$. A challenger $b$ can beat the original leader $a$ exactly when $g_a-g_b<\rho-Z$. Both tests are sharp by assigning any remaining probability to $b$.

For a proposed common $s$ the worst change over losses and keys is $\log(Z/\rho)+D_\infty(g/Z\Vert s)$, where $D_\infty(p\Vert s)=\max_k\log(p_k/s_k)$. The best possible value is $\log(Z/\rho)$, attained at $s=g/Z$. This separates the cost of losing answer mass from the cost of changing the pooled prediction.

**A stress test using the recorded scores.** Suppose each view retains the same fraction of its clean A/B mass. These are hypothetical probability changes, with no new inference.

| Fraction retained | 100% | 99% | 95% | 90% |
|---|---:|---:|---:|---:|
| Main pairs with any feasible common choice, out of 64 | 64 | 38 | 1 | 0 |
| Fitting pairs with any feasible common choice, out of 32 | 32 | 13 | 0 | 0 |
| Fitting pairs admitting a new winner | 7 | 0 | 0 | 0 |

At 95% retention only 25 versus 36 remains possible among the main pairs. Its threshold is about 94.5314%. In the binary case, $\log Z=\phi(\bar m)-\operatorname{mean}_i\phi(m_i)$ using the aligned margins. The [integer check](code/mass_room.py) uses this identity at all 101 retention settings on all 160 pairs. [Try the 64 main pairs in Figure 18.5](https://localsymmetry.github.io/hidden-information-book/ch18.html#fig-mass_room).

## Reproduce the central checks

From this directory, use Python 3.10 or newer with assertions enabled. The first five numerical checks and the exporter use the standard library. The memory check uses NumPy. The optional controller replay and probe example use CPU PyTorch. No step downloads a model.

```sh
sha256sum -c SHA256SUMS
python3 -B panel/compose_verification.py .
python3 -B panel/mixture_verification.py .
python3 -B code/chord.py
python3 -B code/common_choice.py
python3 -B code/mass_room.py
python3 -B code/book_export.py --output ouro.json
python3 -B panel/memory_quotient.py data/memory.json.gz
python3 -B instrument/replay.py
python3 -B instrument/example.py
```

- [Recorded book data and its small checker](https://github.com/LocalSymmetry/hidden-information-book/tree/main/labs/recordings) use decimal midpoints for teaching. The checker accepts the exported file as its first argument. The proof scripts above use integer interval bounds for the two losses and the final curve.
- [Probe and controller](instrument/README.md) explain the API. The replay fits its proposals using only endpoint probabilities. It checks all 160 stored switch decisions. It collapses outside probability to one category, which preserves both losses.
- [Memory check](panel/memory_quotient.py) tests the recorded response tables. The differential model describes infinitesimal changes. In particular, resetting the displayed probabilities does not restore the full state.
- [Lean files](proofs/) check algebraic steps, including cancellation, elimination and memory updates. With Lean 4.37.1 run `for f in proofs/*.lean; do lean "$f" || exit 1; done`. The neighboring logs show the axioms used. The calculus, transformer and interval programs are separate checks.
- Rebuild the note in `paper/` by running `pdflatex -halt-on-error Composition.tex` twice. The figures are supplied as vector PDFs.

**Where verification starts.** The package contains scalar polynomials, coefficient bounds, response tables, probabilities, digests and the fitted comparison records. The input digests preserve the original provenance, including references to upstream files outside this release. The large trajectory archives, checkpoint and fitted weight rows are absent. The public checks start at the supplied measurements. They do not repeat the checkpoint runs or certify the entire floating-point computation. The longer interactive notebook also shows exploratory experiments beyond these checks.

## Prior work and scope

[Hu et al.](https://arxiv.org/abs/2106.09685) introduced LoRA. [Gurnee et al.](https://arxiv.org/pdf/2607.15495v1#page=7) build a lens from averaged Jacobians and define J-space using sparse combinations of lens vectors. Our probe measures directional derivatives on a particular run. [Sundararajan, Taly and Yan](https://arxiv.org/abs/1703.01365) study integrated gradients. [Wang et al.](https://arxiv.org/abs/2610.10623) examine interactions across loops, and [Gahlot](https://doi.org/10.5281/zenodo.24660822) compares looped adapters with strong controls.

[Loog, equations (9) and (10)](https://arxiv.org/pdf/1503.00269v2#page=10), compares two fits under the same unknown labels. We keep one sign per group through a sequence of runs. For the last write, put $x=P_A/P_B$ and $U(x)=1/P_B$. Then $H(q)=(1-q)U(q/(1-q))$ is a [perspective](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=103). The relative logit inequality tests its curvature on the incoming states.

[Chun and Shachter, Example 2](https://arxiv.org/pdf/1202.3710v1#page=5), give the logarithmic pool and its equal gain for every answer. We ask how much probability remains available to change the winner after protecting both mean losses. The [attribution notes for Chapter 18](https://github.com/LocalSymmetry/hidden-information-book/tree/main/labs/chapter18) trace these steps to earlier work. We leave priority for the specific formulations open.
