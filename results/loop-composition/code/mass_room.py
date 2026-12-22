"""Retain a fraction of each view's clean A/B mass. Can a common choice protect both losses?

No network evaluation. This is a counterfactual about possible output
distributions for the recorded logits. A fraction of 1 preserves mass.
"""

from fractions import Fraction as Q
from functools import lru_cache
from common_choice import tables
from enclose import LOG_TWO, hull, iv, logprob, loss, mean, phi, sign

RATIOS = (100, 99, 95, 90)
GRID = tuple(range(1000, 899, -1))


@lru_cache(maxsize=None)
def log_ratio(tick):
    frac = iv(Q(tick, 1000))
    if tick == 1000:
        return iv(0)
    return hull(logprob(frac.l), logprob(frac.h))


def screen(block):
    # Write p_i(A) = exp(m_i/2 - phi(m_i)), and similarly for B.
    # Feasible iff ratio >= Z. A new binary winner requires ratio > 2*g_w.
    average = mean(block)
    assert average.sign()
    log_z = phi(average) - mean([phi(x) for x in block])
    log_twice = LOG_TWO - mean([loss(average.sign() * x) for x in block])
    assert log_z.h < 0 and log_z.h < log_twice.l
    results = []
    for tick in GRID:
        require = log_ratio(tick)
        a, b = require - log_z, require - log_twice
        assert a.sign() and b.sign()
        results.append(0 if a.h < 0 else 2 if b.l > 0 else 1)
    return results


def analyze():
    result = {}
    print("Retained percentages", RATIOS)
    print("Triples count none, possible with original winner, possible with switch.")
    for name, pairs, n, entries in tables():
        m = [sign(i) * p.val(iv(0)) for i, (_, p) in enumerate(entries)]
        assert len(m) == len(pairs) * n
        choices = [screen(m[i : i + n]) for i in range(0, len(m), n)]
        assert all(row == sorted(row, reverse=True) for row in choices)
        counts = [tuple(column.count(k) for k in range(3)) for column in zip(*choices, strict=True)]
        counts = [counts[1000 - 10 * p] for p in RATIOS]
        if name == "main":
            survivors = [p for p, row in zip(pairs, choices, strict=True) if row[50]]
            assert list(map(list, survivors)) == [[25, 36]]
        print(name, counts)
        result[name] = counts
    assert result == dict(
        main=[(0, 64, 0), (26, 38, 0), (63, 1, 0), (64, 0, 0)],
        fit=[(0, 25, 7), (19, 13, 0), (32, 0, 0), (32, 0, 0)],
        reserve=[(0, 32, 0), (10, 22, 0), (32, 0, 0), (32, 0, 0)],
        wording=[(0, 16, 0), (0, 16, 0), (16, 0, 0), (16, 0, 0)],
        digits=[(0, 16, 0), (5, 11, 0), (16, 0, 0), (16, 0, 0)],
    )
    print("All 160 groups checked at every tenth of a percent from 90% to 100%.")
    return result


if __name__ == "__main__":
    analyze()
