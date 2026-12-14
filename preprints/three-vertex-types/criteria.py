"""Count targets satisfying the local hypotheses in Support.lean.
Only the target is inspected. This does not enumerate rivals or prove a minimum."""
import sys
import networkx as nx


def conditions(t):
    degree = dict(t.degree())
    seen = {w: {degree[v] for v in t[w]} for w in t}
    leaves = [z for z in t if degree[z] == 1]
    supports = {z: degree[next(iter(t[z]))] for z in leaves}
    eligible = [(z, w) for z in leaves for w in t if supports[z] not in seen[w]]
    if not eligible:
        return False, False, False, False
    separated = {
        c for c in t
        if {d - 1 for d in seen[c]}.isdisjoint(
            degree[v] for v in t if v != c and v not in t[c])
    }
    pair = any(z in separated or w in separated for z, w in eligible)
    return True, bool(separated), pair, any(z in separated for z, _ in eligible)


def check(n):
    counts = [0] * 4
    total = 0
    for t in nx.nonisomorphic_trees(n):
        total += 1
        row = conditions(t)
        assert tuple(sorted(row, reverse=True)) == row
        for i, value in enumerate(row):
            counts[i] += value
    print(n, total, *counts, flush=True)


if __name__ == "__main__":
    print("n trees moments three two unique_parent")
    for n in range(3, 1 + int(sys.argv[1] if len(sys.argv) > 1 else 16)):
        check(n)
