# A probe for a shared low-rank update

Use Python 3.10 or later and PyTorch. The examples run on CPU with no downloads after PyTorch is present. From this directory run

```sh
python replay.py
python controller.py
python example.py
python group.py
python mixture.py
python cost_example.py
python continuous.py
python selection.py
```

Start with `replay.py`. It reproduces all 160 switch decisions from the recorded probabilities of A and B. All other tokens form one outside category. That preserves the two losses under any mixture. The data come from ByteDance/Ouro-1.4B at revision `574fa66` and were extracted by `code/export_views.py` in the main study. The archive includes the Apache 2.0 license. No checkpoint is needed. The synthetic test in `controller.py` checks that outside tokens are mixed correctly when kept separate.

The script `example.py` compares three calculations of the same local change. Differentiate live, hold later pulses fixed and restore their feedback algebraically, then take a small centered difference. It tests ranks one and two, every token of a causal model, and two intervening resets. The group example checks signed increments against explicit answer keys. The mixture example uses only the standard library. The cost example shows a reversal with a linear suffix.

## Run the decision on your model

Make four versions of the same question, in order. Use the original, swap the two options, reverse the question, then do both. You can repeat the block with B printed before A if the correct letter stays the same under the change in print order. Keep the same A and B token IDs. Each argument below has shape `[4, vocabulary]` or `[8, vocabulary]` and holds unnormalized final logits. Every forward pass runs the complete model.

| Argument | Pass 1 | Pass 2 | Pass 3 | Pass 4 |
|---|---:|---:|---:|---:|
| `clean` | 0 | 0 | 0 | 0 |
| `last_on` | 0 | 0 | 0 | 1 |
| `loop_off` | 1 | 0 | 1 | 0 |
| `loop_on` | 1 | 0 | 1 | 1 |

These are gains of the same fixed low-rank factors. The last two runs share their input to the last write, as do the first two.

```python
from controller import decide, aligned_average

out = decide(clean, last_on, loop_off, loop_on, pair=(A, B))
print(out.use_loop, out.worst.tolist())
probs = out.prediction
baseline = aligned_average(clean, (A, B))  # also available as out.clean_average
```

`decide` fits a last-only mixture against clean, then a loop mixture against that stored proposal. Its two worst changes compare the trial to the stored proposal under both possible keys. A single decision covers every view. By default both changes must fall below −0.000000001 nats per view to switch. The chosen output is a matrix of full next-token probabilities. `out.last` and `out.trial` let you inspect the alternatives.

The threshold is a floating-point tolerance for this example. Only the separate interval proof establishes the signs on the recorded data. The implementation requires each move from off to on to increase one answer probability and decrease the other. Keep the full vocabulary on the same device and make sure the answer and outside masses stay representable in double precision. The small price solve runs on CPU. This function makes no training updates. It requires the clean comparison and enough evaluations to produce both candidate paths.

## Measure one model

For the four-pass example below, define a differentiable `run(inject)` which calls `edited=inject(x,y)` once per pass at the same projection and yields one vector of final-position vocabulary logits per pass. Supply one prompt. A projection with input shape `[tokens, d_in]` should pass its output of shape `[tokens, d_out]`. The two column matrices have shapes `[d_out, rank]` and `[d_in, rank]`. A single-vector site is allowed too. At an exit, use `inject(h,h)` after normalization and feed the result into the next pass.

```python
from jspace import live, clamped, close, reset_table

g = [0.5] * 4
tape = live(run, U, V, g, (A, B))
print(tape.reads[0])          # V.T x at each position
print(tape.prices[0][0])      # final margin response along U
print(tape.by_pass)           # margin, D, log M by occurrence
print(tape.direction([1.] * 4))

probe = clamped(run, U, tape.pulses, (A, B), V)
print(close(probe, tape, g, [1.] * 4)[-1])
```

Here A and B are distinct vocabulary IDs, m is the A minus B logit, D is the outside log sum relative to their midpoint, and M is the sum of the two answer probabilities. Use fixed factors, deterministic differentiable operations and the same tokens at every call. The live responses already include later uses. The second calculation is a check. A dense return table grows quadratically with the number of scalar pulses.

For a separate two-direction experiment use `clamped(run_at_exit, P, pulses, (A, B))` with two independent pulse coefficients at the final position per exit. Pass its `S` to `reset_table`. Check diagonal conditioning first. The second returned matrix gives the effect of an earlier change after restoring every intermediate pair of readings. Its blocks more than one pass below the diagonal test for hidden history. These are local effects.

## Compose a final loss across passes

Collect each prompt's `tape.values[-1]` in a PyTorch tensor of shape `[groups,4,3]`. Order the four views as original, swap, reversed question and both. The columns are m, D, log M. Likewise stack `tape.direction(schedule)` for a directional derivative. The final-only reading with the earlier writes enabled still requires the complete model suffix.

```python
from group import change, slope, compose, mix_orders

z = change(clean, edited)
print(z.worst())                  # conditional, full
print(z.active_right(slope(edited, velocity)))
r = compose([clean, first, first_third, edited])
print(r["fixed"], r["separate"])
print(r["bounds"][1], r["order"][0])  # best one group to carry

runs = {frozenset(): clean, frozenset([3]): third,
        frozenset([1,3]): first_third, frozenset([3,4]): third_last,
        frozenset([1,3,4]): edited}
q = mix_orders(runs, {(3,1,4): .5, (3,4,1): .5})
print(q["separate"])
```

In this example `third` has only write 3 enabled. Each run still uses chronology 1 through 4. A mixture of comparison orders changes the bound. It leaves the actual edited model alone. To require the same key across two equally weighted print orders, store their four-view groups next to one another with the same label assignment first. Use `z.link(2)`, `compose(...,repeat=2)`, or `mix_orders(...,repeat=2)`. At exact zeros the right derivative uses the absolute slope. Numerical near-ties need a separate sign bound.

## Choose between two final predictions

The function `mix_weights` in `mixture.py` uses the same views and orientation signs. It takes **unconditional** next-token probabilities for A and B on each view. Compute the final prediction twice on the same incoming state, once with the last write off and once with it full. Call the two lists of probability pairs `off` and `on`. Keep the baseline pairs in `ref`. Each prediction must have a positive probability for each letter. Moving to the other endpoint must raise one letter and lower the other. Use eight rows to require a shared orientation over both print orders.

```python
from mixture import mix_weights, mix

last = mix_weights(ref, last_off, last_on)
stored = [mix(a,b,w) for a,b,w in zip(last_off,last_on,last.weights)]
trial = mix_weights(stored, loop_off, loop_on)
use_loop = max(trial.conditional, trial.full) < 0
```

The last line is a floating-point proposal. Verify small gaps before acting. Use the same decision for the entire group. For each selected view return the weighted **probabilities** of all vocabulary tokens, with the weight on the full endpoint. Tensor code can use `(1-w)*p0 + w*p1`. Weighting logits, or randomly choosing a gain and averaging the resulting losses, gives different comparisons.

The solver minimizes the largest of the four changes on the two endpoint segments, using two prices shared by the group. It can be used on one segment per view regardless of the curvature of other possible outputs. To extend optimality to any mixture of intermediate final strengths, check strict monotonicity of the answer odds and concavity of reciprocal answer mass against conditional probability of A. The paper gives a sufficient derivative test. Always compare with the aligned clean average if the application permits that output.

## Price a direction

The independent module `price.py` handles a fixed affine vocabulary head and unrestricted hidden corrections immediately before it. It assumes unchanged A/B margin and a positive decrease in D. For one third-exit proposal e, restrict `suffix` to the later computation that produces the final hidden vector.

```python
import torch
from price import BinaryHead

head = BinaryHead(vocabulary_weight, (A, B), bias=None)
x, Je = torch.func.jvp(suffix, (h3,), (e,))
R = head.price(x, e, Je)
y = suffix(h3 + e)
suggestion, lower, gap = head.project(x, y, drop=0.10, steps=2)
```

A return R above one suggests a trial in the clean linear model. The last method reprojects the incoming point with updated supporting planes. A positive gap requires further correction. Float calculations are diagnostics. An actual guarantee needs checked head constants, feasibility, rounding and an upper bound on the repair. The research notebook supplies those separately for one pinned model.

To price several writes together, take a live trace at zero gates with the callback on just the normalized last token at each exit. With `h4` the clean last state, use

```python
fees = [(U @ b).norm() for b in clean_trace.reads[:-1]]
plan = head.schedules(h4, fees, clean_trace.by_pass[:2, :-1], drop=.10)
print(plan["order"][:2])
```

This retains each signed margin change and the benefit along the mass direction after projecting out the margin. It enumerates the binary schedules, so use it on short loops. A schedule is a string in chronological order. For example, 011 turns on the second and third early writes.

The function `head.balance` takes the final incoming states reached by enabling successively longer prefixes of the actual writes. It also requires their lengths, a direct optimal contact and a feasible final point for the changed path. The terms show the contribution of each write, the cost of turning the last adjustment, the penalty for redistributing probability among other tokens and any excess over the requested target. See `cost_example.py` for all arguments.

The full Hidden Information composition notebook also contains an Ouro adapter. It needs the separate saved records and model, so it is omitted from the small example package.

## Let the early strengths vary

There is a continuous planning step for those same measurements. It needs only the standard library. Given the result of `head.schedules` above, run

```python
from continuous import solve, certificate

a, b = plan["margin"], plan["benefit"]
fees, beta = plan["fees"], plan["beta"]
p = solve(a, b, fees, beta)
print(p["strength"], p["price"], p["gap"])
lo, hi = certificate(a, b, fees, beta, p["strength"], p["price"])
```

The strengths lie between zero and one. The pair called `price` gives a global lower bound for the specified linear prediction problem. The function `certificate` uses rational arithmetic on the given inputs and returns the two bounds as fractions. The displayed float endpoints are approximations. Inspect the gap before trusting a plan. Run with assertions enabled, positive target, nonnegative fees and finite numbers on ordinary scales.

This reference implementation enumerates active sets. Use short loops. In the linear problem with strictly positive fees it is sufficient to consider at most two fractional gates. An arbitrary nonlinear suffix can require a fractional strength at every pass. Carry out a real trial and measure the state before accepting it. Run `python continuous.py` for four examples.

## Test several routes at one plane

Let `incumbent` be the incoming state of the best route checked so far. Use the first projection as the point of support for every competitor.

```python
anchor, _, _ = head.project(h4, incumbent, drop=.10, steps=1)
prices = head.screen(h4, anchor, arrivals, actual_early_lengths, drop=.10)
print(prices["lower"])
```

Each arrival is the actual vector before the final correction. Each fee is the sum of the actual early lengths on that route. Use the same target for all. A lower price strictly above a known feasible upper price rules out that route in real arithmetic. An inconclusive test calls for a more accurate price. The probe uses floating-point arithmetic and does not bound roundoff.

## Stop when the bounds separate

Use `selection.py` for a finite set of arrivals. Supply one initial lower cost per route. The function `price(i)` computes a lower and a feasible upper cost for route i. Its third return value can be a vector of lower costs for all the routes from a new common plane, or `None`. Include actual early charges in every cost. Use exact or outward-rounded bounds to make a proof.

```python
from selection import choose

decision = choose(initial_lower_costs, price)
print(decision.tried)
if decision.proven:
    print("Unique cheapest route", decision.route)
else:
    print("Other routes still possible", decision.undecided)
```

The routine tries routes in order of their initial bounds. For a route already priced it uses the route's own lower bound. For the others it takes the larger of the initial bound and the new one from the leader. It stops on strict separation or after pricing every route. Running `python selection.py` checks a change of leader, an overlap and a tie. This example uses integers and needs no model.
