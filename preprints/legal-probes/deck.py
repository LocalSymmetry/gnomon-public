"""Six vertices and six edges. Positive and negative tests for additive deck probes.

Uses unlabelled simple graphs with isolated vertices retained. All arithmetic is exact.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, combinations
from math import comb, gcd, lcm, prod
import legal

N = 6
V = range(N)
E = list(combinations(V, 2))
BIT = {e:1 << k for k,e in enumerate(E)}
def edge(a,b):
    return BIT[tuple(sorted((a,b)))]


def graph(es):
    return sum(edge(*p) for p in es)


def edges(x):
    return [e for e in E if BIT[e] & x]


def catalogue(m):
    """Generate all labelled masks and assign their least orbit representatives."""
    owner = {}
    reps = []
    maps = [[edge(p[a],p[b]) for a,b in E] for p in permutations(V)]
    for indices in combinations(range(len(E)),m):
        x = sum(1<<i for i in indices)
        if x in owner:
            continue
        orbit = {sum(t[i] for i in indices) for t in maps}
        least = min(orbit)
        reps.append(least)
        owner.update({y:least for y in orbit})
    assert len(owner) == comb(len(E),m)
    return sorted(reps),owner


def cards(x):
    return (x ^ BIT[e] for e in edges(x))


TRIPLES = [(edge(a,b),edge(b,c),edge(a,c)) for a,b,c in permutations(V,3)]


@lru_cache(maxsize=None)
def pattern(x, s):
    return Q(sum(all(x & row[i] for i in range(3) if s>>i&1)
                 for row in TRIPLES), len(TRIPLES))


def walsh(x,s):
    return Q(sum(prod(1 if x&t else -1 for i,t in enumerate(row) if s>>i&1)
                 for row in TRIPLES),len(TRIPLES))


def from_deck(x,s):
    # Expand prod(2*A_i-1). The calculation below sees only the card multiset.
    deck = list(cards(x))
    return sum((-1)**(s.bit_count()-t.bit_count()) * 2**t.bit_count() *
               sum(pattern(c,t) for c in deck)/(len(deck)-t.bit_count())
               for t in range(8) if (t & s)==t)


def certify():
    X, owner6 = catalogue(6)
    Y, owner5 = catalogue(5)
    columns = [Counter(owner5[c] for c in cards(x)) for x in X]
    D = [[col[y] for col in columns] for y in Y]
    assert len(set(zip(*D))) == len(X)
    print("All six-edge columns distinct:",len(X),"objects,",len(Y),"card types.")
    print("Rank of additive observation matrix:",len(legal.echelon(D,len(X))))
    a = graph((i,(i+1)%6) for i in V)
    b = graph(list(combinations([0,1,2],2))+list(combinations([3,4,5],2)))
    w = [[walsh(x,s) for s in range(8)] for x in (a,b)]
    assert w[0][:7] == w[1][:7] and w[1][7]-w[0][7]==Q(4,5)
    assert all(from_deck(x,s)==walsh(x,s) for x in X for s in range(8))
    print("All",8*len(X),"triple Walsh values replayed from the edge decks.")
    print("C6 and 2K3, cubic values:",w[0][7],w[1][7],"gate difference:",(w[1][7]-w[0][7])/2)

    # Six edges allow a K4 exactly for a K4 plus two isolates.
    target = owner6[graph(combinations(range(4),2))]
    k = X.index(target)
    bad = [v for v in legal.kernel(D,len(X)) if v[k]]
    assert bad
    z = min(bad,key=lambda v:sum(x!=0 for x in v))
    scale = lcm(*(a.denominator for a in z))
    t = [int(a*scale) for a in z]
    div = gcd(*t) * (1 if t[k] > 0 else -1)
    t = [x//div for x in t]
    assert sum(t)==0 and all(sum(a*b for a,b in zip(row,t))==0 for row in D)
    print("A signed deck trade. Bit positions are lexicographic edges on vertices 0 through 5.")
    print("Positive and negative multisets, written as (mask, multiplicity):")
    for sign in (1,-1):
        print([(x,sign*i) for x,i in zip(X,t) if sign*i>0])
    print("Both sizes:",sum(max(0,v) for v in t),"K4 count gap:",t[k],"K4 mask:",target)
    # Check the actual unions of unlabelled card multisets.
    side = lambda s: Counter(owner5[c] for x,i in zip(X,t) for _ in range(max(0,s*i)) for c in cards(x))
    assert side(1)==side(-1)
    return X,Y,D,t


def tree_gates(X,Y,D):
    """One card-presence bit and six extra rows suffice for signed mixtures."""
    def augmented(g):
        return D + [[v*w for v,w in zip(r,g)] for r in D]
    m = len(X)
    exact = lambda rows: len(legal.echelon(rows,m))
    winners = []
    for binary in (False,True):
        good = []
        for y,r in zip(Y,D):
            g = [int(v>0) if binary else v for v in r]
            if exact(augmented(g)) == m:
                good.append(y)
        assert good == [122,617]
        print("Full-rank single-card gates", "presence" if binary else "count", good)
        winners.append(good)
    tree = 122
    assert edges(tree)==[(0,2),(0,4),(0,5),(1,2),(1,3)]
    print("Tree edges:",edges(tree))
    for binary in (False,True):
        g = [int(v>0) if binary else v for v in D[Y.index(tree)]]
        rows = D[:]
        labels = []
        for y, row in zip(Y, augmented(g)[len(Y):]):
            if exact(rows+[row])>len(rows):
                rows.append(row)
                labels.append(y)
        assert len(rows)==m and len(labels)==6
        E = legal.echelon([r+[int(i==j) for j in range(m)] for i,r in enumerate(rows)],2*m)
        inverse = [E[j][m:] for j in range(m)]
        assert all(sum(a*b for a,b in zip(v,w))==int(i==j)
                   for i,v in enumerate(inverse) for j,w in enumerate(zip(*rows)))
        print("Selected extra cards", "presence" if binary else "count", labels)
        if binary:
            subranks = []
            for val in [0,1]:
                selected = [i for i,b in enumerate(g) if b==val]
                rank = len(legal.echelon(([r[i] for i in selected] for r in D),len(selected)))
                assert rank == len(selected)
                subranks.append(rank)
            print("Independent part sizes:",subranks)
    # Quadratic readout recognizes a four-clique plus two isolates.
    s = Y.index(103)
    assert all(u*(u-1)==30*int(x==615) for u,x in zip(D[s],X))
    print("The one-hinge and quadratic clique formulas pass on all 21 types.")
    assert all(max(0,u-1)==5*int(x==615) for u,x in zip(D[s],X))


def small_cube():
    """Search pairings for the opposite-parity witness in the clique proof."""
    internal = edges(615)
    outside = [p for p in E if p not in internal]
    X, owner = catalogue(6)
    for extra in permutations(outside,6):
        paired = list(zip(internal,extra))
        trade = Counter()
        for s in range(64):
            x = graph(pair[(s>>i)&1] for i,pair in enumerate(paired))
            trade[owner[x]] += (-1)**s.bit_count()
        if trade[615] == 1:
            print("A six-pair cancellation certificate:",paired)
            assert sum(trade.values())==0
            Y, c = catalogue(5)
            delta = Counter()
            for x,w in trade.items():
                for f in cards(x):
                    delta[c[f]] += w
            assert all(v==0 for v in delta.values())
            return
    raise AssertionError("no pairing")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact checks.")
    X,Y,D,_ = certify()
    tree_gates(X,Y,D)
    small_cube()
