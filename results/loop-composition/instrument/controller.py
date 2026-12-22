"""Run a four-pass candidate against a fitted last-only reference.

Input rows are ORIGINAL, SWAP, REVERSE, BOTH, optionally repeated in a
second print order. Use one call per underlying question. No labels enter.
The two-price solver uses floats. A switch here is a proposal, not a proof.
"""
from dataclasses import dataclass
import math

import torch

if __package__:
    from .mixture import Plan, mix_weights
    from .group import change
else:
    from mixture import Plan, mix_weights
    from group import change


@dataclass(frozen=True)
class Decision:
    use_loop: bool
    prediction: torch.Tensor     # [views, vocabulary], probabilities
    last: torch.Tensor
    trial: torch.Tensor
    clean_average: torch.Tensor
    worst: torch.Tensor          # trial vs last, conditional then full
    last_plan: Plan
    trial_plan: Plan


def _inputs(logits, pair):
    if (not isinstance(logits, torch.Tensor) or logits.ndim != 2
            or logits.shape[0] not in (4, 8) or logits.shape[1] < 3
            or not logits.is_floating_point() or not bool(logits.isfinite().all())):
        raise ValueError("Provide finite floating-point logits of shape [4 or 8, vocabulary].")
    a, b = pair
    if a == b or not all(type(k) is int and 0 <= k < logits.shape[1] for k in (a, b)):
        raise ValueError("Use two distinct vocabulary indices.")
    return logits.double()


def _signs(z):
    return z.new_tensor((1, -1, -1, 1)).repeat(z.shape[0] // 4)


@torch.no_grad()
def aligned_average(clean, pair):
    """Average the aligned clean margins. Preserve per-view mass and outside probabilities."""
    z = _inputs(clean, pair)
    a, b = pair
    s = _signs(z)
    m = s * (s * (z[:, a] - z[:, b])).mean()
    if not bool(m.isfinite().all()):
        raise ValueError("Margins must be finite at double precision.")
    p = z.softmax(-1)
    mass = p[:, a] + p[:, b]
    p[:, a] = mass * m.sigmoid()
    p[:, b] = mass * (-m).sigmoid()
    return p


def _readings(p, pair):
    a, b = pair
    if not bool((p[:, [a, b]] > 0).all()):
        raise ValueError("The answer probabilities must stay positive at double precision.")
    u = p[:, a].log()
    v = p[:, b].log()
    outside = torch.arange(p.shape[1], device=p.device)
    total = p[:, (outside != a) & (outside != b)].sum(1)
    if not bool((total > 0).all()):
        raise ValueError("Outside mass underflowed. Check the input distribution.")
    return torch.stack((u - v, total.log() - (u + v) / 2, torch.logaddexp(u, v)), 1).reshape(-1, 4, 3)


def _fit(reference, off, on, pair):
    # Use only the two answer probabilities to solve. Apply to the full vocabulary.
    rows = [x[:, list(pair)].tolist() for x in (reference, off, on)]
    plan = mix_weights(*rows)
    w = reference.new_tensor(plan.weights)[:, None]
    return (1 - w) * off + w * on, plan


@torch.no_grad()
def decide(clean, last_on, loop_off, loop_on, pair, *, min_gain=1e-9):
    """A single decision shared by every view of one question.

    Use logits for the four schedules (0,0,0,0), (0,0,0,1), (1,0,1,0),
    (1,0,1,1), with all four passes run on every schedule. The same code
    also works with other preselected prefixes. Both segments must raise
    one answer and lower the other per view. min_gain is a nonnegative
    threshold in nats per view on each worst mean change. It is not an
    interval error bound. This is an inference diagnostic with a CPU solve.
    """
    if not math.isfinite(min_gain) or min_gain < 0:
        raise ValueError("min_gain must be finite and nonnegative.")
    zs = [_inputs(z, pair) for z in (clean, last_on, loop_off, loop_on)]
    if any(z.shape != clean.shape or z.device != clean.device for z in zs):
        raise ValueError("Match views, vocabulary and device across all four schedules.")
    p, l1, t0, t1 = (z.softmax(-1) for z in zs)
    last, lp = _fit(p, p, l1, pair)
    trial, tp = _fit(last, t0, t1, pair)
    # Re-evaluate the actual emitted pair. Keep one orientation for both print orders.
    cost = change(_readings(last, pair), _readings(trial, pair))
    worst = cost.link(len(p) // 4).worst()
    torch.testing.assert_close(worst, worst.new_tensor((tp.conditional, tp.full)),
                               atol=1e-10, rtol=1e-9)
    use = bool(worst.max() < -min_gain)
    return Decision(use, trial if use else last, last, trial,
                    aligned_average(clean, pair), worst, lp, tp)


def _check():
    """Verify the decision on full distributions by scoring both possible keys."""
    for n in (4, 8):
        def logits(x, y, fraction):
            outside = 1 - x - y
            row = [outside * fraction, y, outside * (1 - fraction), x]
            return torch.tensor([row] * n, dtype=torch.float64).log()

        pair = (3, 1)
        clean = logits(.50, .20, .25)
        last_on = logits(.44, .26, .60)
        loop_off = logits(.54, .19, .30)
        loop_on = logits(.22, .52, .60)
        out = decide(clean, last_on, loop_off, loop_on, pair)
        assert out.use_loop
        w = clean.new_tensor(out.trial_plan.weights)[:, None]
        expected = (1 - w) * loop_off.exp() + w * loop_on.exp()
        torch.testing.assert_close(out.prediction, expected)
        torch.testing.assert_close(out.clean_average[:, [0, 2]], clean[:, [0, 2]].exp())
        torch.testing.assert_close(out.clean_average[:, 1], clean.new_full((n,), .35))
        for p in (out.prediction, out.last, out.clean_average):
            torch.testing.assert_close(p.sum(1), p.new_ones(n))
        def loss(p, orientation):
            k = torch.where(orientation * _signs(p) > 0, pair[0], pair[1])
            full = -p.gather(1, k[:, None]).log().mean()
            cond = full + p[:, list(pair)].sum(1).log().mean()
            return torch.stack((cond, full))
        differences = [loss(out.trial, k) - loss(out.last, k) for k in (1, -1)]
        torch.testing.assert_close(torch.stack(differences).amax(0), out.worst)
        fallback = decide(clean, last_on, clean, last_on, pair)
        assert not fallback.use_loop
        torch.testing.assert_close(fallback.prediction, fallback.last)
        print(n, 'views, worst conditional and full changes', out.worst.tolist())
    print('Both keys, both print settings, full distributions and fallback passed.')


if __name__ == '__main__':
    _check()
