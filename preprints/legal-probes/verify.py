"""Exact certificates for the protected six-sign bank. Standard library only."""
import json
from pathlib import Path
from itertools import combinations
from fractions import Fraction
from math import comb
import legal

BITS = [1 << i for i in range(6)]
MODES = [t for t in range(64) if t.bit_count() in (3, 5)]
EVEN = [t for t in range(1, 64) if t.bit_count() % 2 == 0]
OLD = [{33:1}, {46:1}, {54:1}, {27:1}, {5:1, 60:1}]


def family(g):
    return [[g.get(i ^ t, 0) for t in MODES] for i in BITS]


def read():
    data = json.loads(Path(__file__).with_name("even30.json").read_text(encoding="utf8"))
    terms = [{int(m):v for m,v in g.items()} for g in data["terms"]]
    return terms, data["weights"], data["denominator"]


def actual_integer_rows():
    terms, weights, scale = read()
    assert len(terms) == len(weights) == 5 and scale > 0
    assert sum(map(len, terms)) == 9
    rows, denominators = [], []
    for g, W in zip(terms, weights):
        assert set(g) <= set(EVEN) and all(g.values()) and len(W) == 6
        den = 2 * scale * sum(map(abs, g.values()))
        for w in W:
            assert len(w) == 6 and 0 < sum(i*i for i in w) <= scale*scale
            rows.append([sum(a*g.get(i ^ t, 0) for i,a in zip(BITS,w)) for t in MODES])
            denominators.append(den)
    return rows, denominators


def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))


def det4(a, b, c, d):
    val = 0
    for k in range(4):
        p,q,r = [u[:k]+u[k+1:] for u in (b,c,d)]
        val += (-1)**k * a[k] * det3(p,q,r)
    return val


def exact_distance():
    # Nonzero row scalings leave every deletion rank unchanged.
    rows, _ = actual_integer_rows()
    E = legal.echelon(zip(*rows), 30)
    assert len(E) == 26
    # Reduced row echelon form gives an integer basis for the left kernel
    # after clearing denominators, with pivots in the four free positions.
    from math import lcm, gcd
    H = []
    for x in legal.kernel(zip(*rows), 30):
        den = lcm(*(a.denominator for a in x))
        h = [int(a*den) for a in x]
        p = gcd(*h)
        H.append([i//p for i in h])
    assert len(H) == 4
    assert all(not sum(a*b for a,b in zip(h,v)) for h in H for v in zip(*rows))
    columns = list(zip(*H))
    count = 0
    for D in combinations(range(30),4):
        assert det4(*(columns[i] for i in D)) != 0, D
        count += 1
    assert count == comb(30,4)
    print("Integer determinants:",count,"of",count,"nonzero. Rank 26. Distance 5.")


def edges(support):
    # Axis-to-unknown incidence ignoring every coefficient and cancellation.
    return [tuple(i ^ c for c in support if i ^ c in MODES) for i in BITS]


def possible(supports):
    # A nonzero maximal minor needs a distinct column for each row.
    graph = [r for s in supports for r in edges(s)]
    matched = {}
    def visit(i, seen):
        for t in graph[i]:
            if t in seen:
                continue
            seen.add(t)
            if t not in matched or visit(matched[t], seen):
                matched[t] = i
                return True
        return False
    return all(visit(i, set()) for i in sorted(range(len(graph)), key=lambda i:len(graph[i])))


def eight_term_obstruction():
    # Two pure 4-sets must have disjoint missing pairs, up to relabeling.
    fixed = [(60,), (51,)]
    candidates = [s for s in combinations(EVEN,2) if possible(fixed+[s])]
    # Two identical supports give identical incidence. For any s with one
    # projected row containing at most one entry, using two copies forces
    # a collision on that row. Check repeated supports explicitly.
    from itertools import combinations_with_replacement
    pairs = {(s,t) for s,t in combinations_with_replacement(candidates,2)
             if possible(fixed+[s,t])}
    triples = [list(c) for c in combinations_with_replacement(candidates,3)
               if all(v in pairs for v in combinations(c,2))]
    full = [c for c in triples if len({t for s in fixed+c for r in edges(s) for t in r}) == 26]
    left = [c for c in full if all(possible([f]+c) for f in fixed)]
    print("Two pure families. Candidate pairs, compatible pairs, triples, covering, surviving:",
          len(candidates),len(pairs),len(triples),len(full),len(left))
    assert not left, left


def compare():
    terms, _, _ = read()
    for name, gs, want in [("previous",OLD,[26,34,44]),("redesign",terms,[26,28,30])]:
        fam = list(map(family,gs))
        c = legal.cuts(26, fam)
        if name == "redesign":
            assert c == [max(0, 26 - 6*(5-t.bit_count())) for t in range(32)]
        print(name,"private dimensions:",[c[1<<i] for i in range(5)])
        for e in range(3):
            r = legal.analyze(26, fam, errors=e, counts=[6]*5)
            print(" errors",e,"minimum",r["total"],"allocation",r["optimal_counts"],
                  "defect at 6 each",r["residual"])
            assert r["total"] == r["disjoint_bound"] == want[e]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact checks.")
    compare()
    eight_term_obstruction()
    exact_distance()
