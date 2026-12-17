"""Six signs, exact even-multiplier costs and a constructive WSP. Python 3.10+."""
from itertools import combinations
from math import comb
from contrast import rank


def m(indices):
    """Convert one-based variable names like '2356' to a bit mask."""
    return sum(1 << (int(i)-1) for i in indices)


bits = [1 << i for i in range(6)]
even = [i for i in range(64) if i.bit_count() % 2 == 0]
odd = set(range(64)) - set(even)
single = list(map(m, ["16", "2346", "2356", "1245"]))
pair = [m("13"), m("3456")]
pure = list(map(m, ["16", "26", "1234", "1235", "1245", "3456"]))


def covered(centers):
    return {t ^ i for t in centers for i in bits}


def weights(g):
    # A tuple contains (monomial, coefficient) pairs.
    return [sum(a * (-1)**((x & j).bit_count()) for j, a in g) for x in range(64)]


def linear_rank(gs):
    """Original 64 coordinates, no assumption that a sum gives separate rows."""
    rows = [weights([(t, 1)]) for t in even + bits]
    for g in gs:
        w = weights(g)
        # Multiplying the even part by any even g stays in the even part.
        for row in rows[len(even):len(even)+6]:
            rows.append([x*y for x, y in zip(w, row)])
    return rank(rows)


def run():
    # Enumeration is independent of the five-bit ball proof.
    balls = {c: sum(1 << (c ^ i) for i in bits) for c in even}
    for q in range(7):
        best = tried = ties = 0
        for cs in combinations(even[1:], q):
            b = balls[0]
            for c in cs:
                b |= balls[c]
            size = b.bit_count()
            if size > best:
                best, ties = size, 0
            ties += int(size == best)
            tried += 1
        assert tried == comb(31, q)
        assert best == [6, 12, 18, 24, 26, 30, 32][q]
        if q == 5:
            assert ties == 90
        print(f"{q} extra pure products: {tried} sets, {best} odd, {best+32} total, {ties} optimal sets")

    assert covered([0] + pure) == odd
    known = covered([0] + single)
    assert len(known) == 26
    missing = odd - known
    assert len(missing) == 6
    recovered = set()
    for i in bits:
        outputs = {i ^ j for j in pair}
        assert len(outputs & known) == 1
        recovered.update(outputs - known)
    assert recovered == missing
    assert 4*6 < 32-6
    assert linear_rank([[(c, 1)] for c in pure]) == 64
    base4 = [[(c, 1)] for c in single]
    for t, want in [(0, 61), (1, 64), (-1, 64)]:
        got = linear_rank(base4 + [[(pair[0], 1), (pair[1], t)]])
        assert got == want
        print(f"four products plus chi_13 + {t}*chi_3456: rank {got}")
    # Cost measured in total nonconstant Walsh support as well as families.
    assert len(set(single + pair)) == 6


if __name__ == "__main__":
    run()
