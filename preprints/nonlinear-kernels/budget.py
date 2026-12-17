"""Exact complementary mask design for small integer or rational matrices.

With no arguments run the controls. For a custom case use
    python budget.py case.json
The object has keys n, base and extra. base is a list of rows and extra
is a list of matrices, each with n columns. Use integers or strings like
"1/3". An empty matrix has rank zero. Exponential in n. Python 3.10+.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
import sys

from contrast import rank


def rows(matrix, mask, n):
    return [[entry for i, entry in enumerate(row) if mask >> i & 1]
            for row in matrix]


def stack(n, base, extra, masks, eps=None):
    """With eps set, replace each mask g by 1 + eps*g."""
    assert len(extra) == len(masks)
    out = list(base)
    for A, mask in zip(extra, masks):
        weights = [(mask >> i) & 1 for i in range(n)]
        if eps is not None:
            weights = [1 + eps * t for t in weights]
        out += [[a * w for a, w in zip(row, weights)] for row in A]
    return out


def design(n, base, extra):
    """Return matching lower and upper certificates, bit i = column i."""
    if type(n) is not int or n < 0:
        raise ValueError("n must be nonnegative")
    if any(len(row) != n or any(type(x) not in (int, str, Fraction) for x in row)
           for A in [base, *extra] for row in A):
        raise ValueError("use n entries per row, integers or rational strings")
    B, *As = [[[Fraction(x) for x in row] for row in A] for A in [base, *extra]]
    mats = [B, *As]
    colors = range(len(mats))

    @cache
    def r(j, S):
        return rank(rows(mats[j], S, n))

    def deficiency(S):
        return S.bit_count() - sum(r(j, S) for j in colors)

    witness = max(range(1 << n), key=deficiency)
    k = remaining = deficiency(witness)
    P = [0] * len(mats)
    omitted = 0
    # Process high bits first. All lower bits are unassigned.
    for i in reversed(range(n)):
        x = 1 << i
        def slack(S):
            return (remaining - S.bit_count() +
                    sum(r(j, P[j] | S) - P[j].bit_count() for j in colors))
        tight = [S for S in range(x) if slack(S) == 0]
        if not tight:
            assert remaining > 0
            omitted |= x
            remaining -= 1
            continue
        T = max(tight, key=int.bit_count)
        assert all(S | T == T for S in tight)
        j = next(j for j in colors if r(j, P[j] | T | x) > r(j, P[j] | T))
        P[j] |= x
        assert r(j, P[j]) == P[j].bit_count()
    assert all(a & b == 0 for a, b in combinations(P + [omitted], 2))
    assert sum(P) + omitted == (1 << n) - 1
    actual = n - rank(stack(n, B, As, P[1:]))
    assert actual == k == omitted.bit_count()
    assert k == witness.bit_count() - sum(r(j, witness) for j in colors)
    return dict(nullity=k, witness=witness, restricted_ranks=[r(j, witness) for j in colors],
                masks=P[1:], base_independent=P[0], omitted=omitted)


def exhaustive(n, B, As):
    """Enumerate disjoint masks without using the construction or rank formula."""
    best = n
    for labels in product(range(len(As) + 1), repeat=n):
        masks = [sum(1 << i for i, t in enumerate(labels) if t == j)
                 for j in range(1, len(As) + 1)]
        best = min(best, n - rank(stack(n, B, As, masks)))
    return best


def controls():
    # Four copies of one direction and two independent singleton directions.
    A = [[1,1,1,1,0,0], [0,0,0,0,1,0], [0,0,0,0,0,1]]
    C = [[1,0,1,0,1,1], [0,1,1,1,0,1]]
    cases = [(6, A, [A] * q, 3-q) for q in range(4)]
    cases += [(6, A, [C, A], 0), (4, [], [[[1,1,0,0]], [[0,0,1,1]]], 2),
              (3, [[1,"1/3",0]], [[[1,2,0]]] * 2, 1),
              (0, [], [], 0), (4, [], [[]], 4)]
    count = 0
    for n, B, As, want in cases:
        answer = design(n, B, As)
        brute = exhaustive(n, B, As)
        assert answer["nullity"] == want == brute, (answer, want, brute)
        if B == A and all(a == A for a in As):
            for eps in (Fraction(-1), Fraction(1, 10**8)):
                assert n - rank(stack(n, B, As, answer["masks"], eps)) == want
        count += (len(As)+1)**n
        print(n, len(As), json.dumps(answer, sort_keys=True))
    print(len(cases), "cases verified against", count, "disjoint assignments")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        controls()
    else:
        with open(sys.argv[1], encoding="utf-8") as f:
            print(json.dumps(design(**json.load(f)), indent=2))
