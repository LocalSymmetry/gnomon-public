"""Create the optimal 26 scalar probes for the five-family six-sign example.

Requires the 38 trusted Walsh coefficients. Basis tests run symbolically over
rational numbers, including subtraction of the even part of SiLU. No files are
written. Run with --json to print the machine-readable query and decoder list.
"""
from fractions import Fraction as F
import json
import sys

from six_signs import even, bits, single, pair, covered


def design():
    known = set(even + bits)
    records = []
    for group, terms in enumerate([[c] for c in single] + [pair], 1):
        for j, bit in enumerate(bits, 1):
            outputs = {c ^ bit for c in terms}
            fresh = outputs - known
            if not fresh:
                continue
            assert len(fresh) == 1
            target, = fresh
            records.append(dict(family=group, terms=terms, sign_index=j,
                                recover=target, subtract=sorted(outputs & known)))
            known.add(target)
    assert len(records) == 26 and known == set(range(64))
    assert {r["recover"] for r in records[:20]} == covered([0] + single) - set(bits)
    deps = [i for r in records[20:] for i in r["subtract"] if i not in bits]
    assert len(deps) == len(set(deps)) == 4
    return records


def decode(base, readings, h):
    """h = tanh(1/2) for SiLU. The input base maps integer masks to values."""
    result = dict(base)
    for r, y in zip(design(), readings, strict=True):
        result[r["recover"]] = (2*y - h*sum(result[i] for i in r["terms"])
                                - sum(result[i] for i in r["subtract"]))
    return result


def chi(m, x):
    return (-1)**((m & x).bit_count())


def verify():
    # 2*g*SiLU(x_i) = g*x_i + h*g. Both sides are affine in h and
    # the recurrence only uses h on known base data. Two exact values
    # of h prove the readout identity for every h in this model.
    queries = design()
    for h in (F(0), F(1)):
        rows = [[sum(chi(m, x) for m in r["terms"]) *
                 (chi(1 << (r["sign_index"] - 1), x) + h) / 2
                 for x in range(64)] for r in queries]
        for mode in range(64):
            T = [chi(mode, x) for x in range(64)]
            y = [sum(a*b for a, b in zip(T, row))/64 for row in rows]
            base = {m: int(m == mode) for m in even + bits}
            actual = decode(base, y, h)
            assert actual == {m: int(m == mode) for m in range(64)}
    print("38 trusted, 26 scalar readings, 5 extra families")
    print("64 Walsh modes x 2 exact evaluations of the affine identity passed")
    print("4 disjoint two-variable blocks and 18 singleton blocks")


if __name__ == "__main__":
    if "--json" in sys.argv:
        print(json.dumps({"trusted": sorted(even + bits), "queries": design()}, indent=2))
    else:
        verify()
