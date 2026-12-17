"""Exact scalar budgets for a fixed list of legal measurement families.

Python 3.10+ standard library. Rows are coefficients on the unresolved space.
The design theorem assumes freely selectable real linear combinations per family.
Use integer or rational-string input. Runtime is exponential in family count.
"""
import json
import sys
from fractions import Fraction as Q
from itertools import combinations


def echelon(rows, m):
    """Normalized reduced rows, with pivot indices as keys."""
    basis = {}
    for row in rows:
        if len(row) != m or any(type(v) not in (str, int, Q) for v in row):
            raise ValueError("use m integers or rational strings per row")
        a = list(map(Q, row))
        for i, r in basis.items():
            if a[i]:
                a = [x - a[i]*y for x, y in zip(a, r)]
        j = next((j for j, x in enumerate(a) if x), None)
        if j is None:
            continue
        a = [x / a[j] for x in a]
        for i, r in basis.items():
            if r[j]:
                basis[i] = [x - r[j]*y for x, y in zip(r, a)]
        basis[j] = a
    return basis


def kernel(rows, m):
    """A basis of the common kernel, empty when the rows span."""
    E = echelon(rows, m)
    for j in range(m):
        if j not in E:
            x = [Q(int(i == j)) for i in range(m)]
            for i, r in E.items():
                x[i] = -r[j]
            yield x


def indices(t):
    return [i for i in range(t.bit_length()) if t >> i & 1]


def mass(ns, t):
    return sum(ns[i] for i in indices(t))


def cuts(m, families):
    """c[T] counts dimensions invisible outside the family set T."""
    q = len(families)
    out = []
    for t in range(1 << q):
        outside = (r for j, W in enumerate(families) if not t >> j & 1 for r in W)
        out.append(m - len(echelon(outside, m)))
    return out


def partition_bound(b):
    """Best disjoint cut sum. Exact when every family is essential."""
    best = [(0, [])]
    for t in range(1, len(b)):
        u, a = t, t & -t
        pick = (-1, [])
        while u:
            if u & a:
                v, parts = best[t ^ u]
                if v + b[u] > pick[0]:
                    pick = (v + b[u], [u] + parts)
            u = (u-1) & t
        best.append(pick)
    return best[-1]


def optimize(b, q):
    # Greedily minimize each component, keeping the cuts feasible.
    n = [max(b)] * q
    for i in range(q):
        n[i] = 0
        n[i] = max([0] + [b[t] - mass(n, t) for t in range(1 << q) if t >> i & 1])
    lb, parts = partition_bound(b)
    if sum(n) > lb:
        # Redundant families can make a partition bound strict. Search
        # only for a strictly cheaper integer vector than the incumbent.
        def search(prefix):
            nonlocal n
            r = len(prefix)
            if sum(n) == lb or sum(prefix) >= sum(n):
                return
            if r == q:
                n = prefix
                return
            lo = max(b[t | (1 << r)] - mass(prefix, t) for t in range(1 << r))
            for v in range(max(0, lo), sum(n) - sum(prefix)):
                search(prefix + [v])
        search([])
    assert all(mass(n, t) >= v for t, v in enumerate(b))
    return n, lb, [indices(t) for t in parts]


def analyze(m, families, errors=0, erasures=0, counts=None):
    if any(type(x) is not int or x < 0 for x in (m, errors, erasures)):
        raise ValueError("m, errors and erasures must be nonnegative integers")
    q = len(families)
    s = 2*errors + erasures
    c = cuts(m, families)
    if c[0]:
        v = next(kernel((r for W in families for r in W), m))
        return dict(possible=False, common_nullity=c[0], invisible=list(map(str, v)))
    b = [0 if not d else d + s for d in c]
    n, lb, parts = optimize(b, q)
    essential = [i for i in range(q) if c[1 << i]]
    if len(essential) == q:
        assert sum(n) == lb
    result = dict(possible=True, essential=essential, optimal_counts=n, total=sum(n),
                  disjoint_bound=lb, partition=parts, private_dimensions=c)
    if counts is not None:
        if len(counts) != q or any(type(v) is not int or v < 0 for v in counts):
            raise ValueError("supply one nonnegative integer count per family")
        delta, t = max((v - max(0, mass(counts, t)-s), t) for t, v in enumerate(c))
        result.update(given_counts=counts, residual=delta, sufficient=(delta == 0))
        if delta:
            outside = (r for i, W in enumerate(families) if not t >> i & 1 for r in W)
            result.update(obstruction=indices(t),
                          private_basis=[list(map(str, x)) for x in kernel(outside, m)])
    return result


def attack(rows, m, errors=0, erasures=0):
    """Exhaust small fixed banks. Return two histories, or None if protected."""
    if any(type(x) is not int or x < 0 for x in (m, errors, erasures)):
        raise ValueError("use nonnegative integer parameters")
    n = len(rows)
    for D in combinations(range(n), min(n, 2*errors+erasures)):
        v = next(kernel([r for i, r in enumerate(rows) if i not in D], m), None)
        if v is None:
            continue
        vread = [sum(Q(a)*b for a, b in zip(row, v)) for row in rows]
        gone = D[:erasures]
        bad0, bad1 = D[erasures:erasures+errors], D[erasures+errors:]
        received = [None if i in gone else str(x if i in bad0 else 0)
                    for i, x in enumerate(vread)]
        assert all(i in D or x == 0 for i, x in enumerate(vread))
        return dict(first=["0"]*m, second=list(map(str, v)), erased=gone,
                    bad_first=bad0, bad_second=bad1, received=received)
    return None


def from_masks(n, base, observation, masks, errors=0, erasures=0, counts=None):
    """Convert B and A to the calculator's coordinates. Each g gives A diag(g).
    Rows of B are trusted. Rows of A can be combined freely within each mask.
    """
    def read(v):
        if len(v) != n or any(type(x) not in (int,str,Q) for x in v):
            raise ValueError("use n integers or rational strings per row")
        return list(map(Q,v))
    if type(n) is not int or n < 0:
        raise ValueError("n must be a nonnegative integer")
    Z = list(kernel(base,n))
    A = list(map(read,observation))
    families = []
    for g in map(read,masks):
        fam = [[sum(a*b*c for a,b,c in zip(row,g,z)) for z in Z] for row in A]
        families.append(fam)
    result = analyze(len(Z),families,errors,erasures,counts)
    result["base_nullity"] = len(Z)
    def lift(x):
        return [str(sum(Q(a)*v[i] for a,v in zip(x,Z))) for i in range(n)]
    if not result["possible"]:
        result["invisible_input"] = lift(result["invisible"])
    if result.get("residual",0):
        result["private_basis_input"] = [lift(x) for x in result["private_basis"]]
    return result

if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf8") as f:
        case = json.load(f)
    solve = attack if "rows" in case else from_masks if "masks" in case else analyze
    print(json.dumps(solve(**case), indent=2))
