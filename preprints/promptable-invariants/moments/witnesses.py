"""Reconstruct the witnesses. Check powers and sampling laws independently."""
from collections import Counter
from math import comb

# Each tuple denotes the polynomial product of (1 - z**t) over its entries t.
factors = {
    2: (1, 1, 2),
    3: (1, 1, 2, 3),
    4: (1, 1, 1, 2, 3),
    5: (1, 1, 2, 3, 4, 5),
    6: (1, 1, 2, 2, 3, 4, 5),
    7: (1, 1, 2, 2, 3, 4, 5, 7),
}


def partitions(shifts):
    coefficients = [1]
    for t in shifts:
        product = coefficients + [0] * t
        for i, c in enumerate(coefficients):
            product[i + t] -= c
        coefficients = product

    def side(sign):
        return [i for i in range(len(coefficients) - 1, 0, -1)
                for _ in range(sign * coefficients[i])]

    return side(1), side(-1)


def powers(parts, k):
    return [sum(x**r for x in parts) for r in range(1, k + 1)]


def sample_counts(parts, k):
    """Count subsets by the unordered sizes of their nonempty intersections."""
    counts = Counter({(): 1})
    for x in parts:
        new = counts.copy()
        for shape, count in counts.items():
            for r in range(1, min(x, k - sum(shape)) + 1):
                enlarged = tuple(sorted(shape + (r,)))
                new[enlarged] += count * comb(x, r)
        counts = new
    for r in range(k + 1):
        if sum(v for s, v in counts.items() if sum(s) == r) != comb(sum(parts), r):
            raise ValueError("incorrect sample count")
    return counts


if __name__ == "__main__":
    for k, shifts in factors.items():
        a, b = partitions(shifts)
        if a == b or powers(a, k) != powers(b, k) or powers(a, k + 1) == powers(b, k + 1):
            raise ValueError(f"invalid witness at order {k}")
        if sample_counts(a, k) != sample_counts(b, k):
            raise ValueError(f"different sampling laws at order {k}")
        print(f"k={k} n={sum(a)}  A={a}  B={b}")
        print(f"  common powers = {powers(a, k)}")
        print(f"  sample counts agree through order {k}")
