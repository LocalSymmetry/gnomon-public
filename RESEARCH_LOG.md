# Gnomon research log

[Researcher guide](docs/researcher-guide.md) · [The Elements of Gnomon](ELEMENTS_OF_GNOMON.md) · [Prior work](NOVELTY_AND_PRIOR_ART.md) · [Hidden Information](https://localsymmetry.github.io/hidden-information-book/)

## 22 December 2026 · What comes back on the next pass?

Ask a model whether 16 or 25 is larger. Let it read the question four times. Put the same small change to a weight matrix on each pass. On the first pass the token just before the answer points one way. Add the other seventeen tokens and the sign flips.

[Inspect all 72 contributions](https://localsymmetry.github.io/hidden-information-book/labs/loop-returns.html#signed) · [Read the illustrated note](results/loop-composition/paper/Composition.pdf) · [Replay the evidence](results/loop-composition/)

[![Four passes by eighteen token positions. The last position contributes minus 0.01507 on the first pass. The sum is plus 0.04350.](results/loop-composition/Hidden-Information-J-space.png)](https://localsymmetry.github.io/hidden-information-book/labs/loop-returns.html#signed)

**The calculation that changed our conclusion.** Each time we enable another write, we run the model to the end. The right answer to the question stays the same between runs. Taking a fresh worst case at every step lets the answer change. On 32 fitting pairs, that gave a bound of about **+74.4** millionths of a nat per view at half strength on the last pass. Adding the signed changes first gave **−609.9**. Negative means lower loss.

**What the final pass can already do.** On 8,448 stored inputs to the last write, mixing the two endpoint predictions can keep the A/B odds of any interior strength and increase both answer probabilities. In [one example](https://localsymmetry.github.io/hidden-information-book/labs/loop-returns.html#chord) this improves full log loss while leaving the preferred answer wrong.

**What won.** We gave both the last-only and early-write schedules that mixing option. On 43 of 64 pairs a refitted loop improved both mean losses under either answer orientation against the stored last-only plan. Keeping the last-only plan elsewhere gave 453 correct A/B choices in 512 presentations. A simpler control took the unedited scores, aligned the eight versions of each question, then averaged them. It got **512 of 512**. With different comparison words the switch used the loop on **0 of 16** pairs.

**Could a different common answer win?** Before consulting the arithmetic key, take the geometric mean probability of each aligned letter. Protecting the old mean conditional log loss for every key requires covering both means. On all 64 main pairs the larger mean was already above one half. A common prediction satisfying that guarantee had no room to change the winner. On 7 of the 32 fitting pairs it did. [Check the calculation](results/loop-composition/code/common_choice.py) · [Work the two-view example](https://localsymmetry.github.io/hidden-information-book/ch18.html#when-can-a-different-choice-win)

**How much probability could the answers lose?** Suppose each view kept 99% of its original A/B mass. Only 38 of the 64 pairs would still admit any common prediction protecting both mean losses on either answer. At 95%, only 25 versus 36 survives. At 90%, none do. The threshold for each pair is the sum of the two geometric means. This is a hypothetical change to the recorded outputs. [Move the threshold in Figure 18.5](https://localsymmetry.github.io/hidden-information-book/ch18.html#fig-mass_room) · [Check all 101 settings](results/loop-composition/code/mass_room.py).

**Which parts were already known?** [Patrini et al.](https://proceedings.mlr.press/v48/patrini16.pdf#page=3) give the logistic loss split. The curve uses a [perspective transformation](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=103). [Chun and Shachter](https://arxiv.org/pdf/1202.3710v1#page=5) give the equal gain from logarithmic pooling, and [Denœux](https://arxiv.org/pdf/1807.01846v3#page=5) describes interval dominance. We worked out how to apply these results when one answer key stays fixed, other tokens affect the last write, and an edit can change answer mass. The [Chapter 18 source notes](https://github.com/LocalSymmetry/hidden-information-book/tree/main/labs/chapter18) give the reductions and dated records for all seven statements.

The 512 presentations are 64 groups. This retrospective experiment on Ouro-1.4B requires multiple presentations and both candidate paths for the switch. It leaves open whether feedback can help on a new question when the model has to produce the useful information itself.

**Follow the experiment in the [Research companion to *Hidden Information*](https://localsymmetry.github.io/hidden-information-book/companion.html).** [Study 13](https://localsymmetry.github.io/hidden-information-book/study13.html) follows the 72 writes through two resets. [Study 14](https://localsymmetry.github.io/hidden-information-book/study14.html#the-control-that-won) compares the edit with an unedited average. You can [check which answers changed](docs/consumer-compute-guide.md#replay-the-decisions) on a laptop.

[Chapter 18](https://localsymmetry.github.io/hidden-information-book/ch18.html#what-should-we-measure-on-each-pass) · [Try the two resets](https://localsymmetry.github.io/hidden-information-book/labs/loop-returns.html#memory) · [See when the switch fires](https://localsymmetry.github.io/hidden-information-book/labs/loop-returns.html#switchTest)
