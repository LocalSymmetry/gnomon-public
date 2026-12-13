"""Gnomon • finite checks for What a prompt can see.

Run with Python 3.10 or later. No dependencies, network, datasets or fitted
parameters. Inputs here are invented colorings, small tables and grid samples.
These checks do not verify the cited manuscripts.

Each test has an independent oracle. The circuit counts per-item degrees.
The coloring reference counts triples directly. Grid powers use integers.
The last experiment receives independently relabeled and shuffled tables.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, isclose, log2, sqrt
from random import Random


def relu(z):
    return max(z, 0)


def profile_from_items(items, m):
    """Keep one anchor through a nonlinear gate, then pool."""
    n = len(items)
    degrees = [sum(a == b for b in items) for a in items]
    h = [0] * (n + 1)
    for t in range(1, n + 1):
        v = sum(relu(d-t+1) - 2*relu(d-t) + relu(d-t-1) for d in degrees)
        h[t], residue = divmod(v, t)
        assert residue == 0
    h[0] = m - sum(h)
    assert h[0] >= 0
    return tuple(h)


def sizes(n, m, cap=None):
    """All m-part profiles of n, in decreasing order, including empty classes."""
    if not m:
        if n == 0:
            yield ()
        return
    for t in range(min(n, n if cap is None else cap), (n+m-1)//m-1, -1):
        for rest in sizes(n-t, m-1, t):
            yield (t,) + rest


def hist_of_sizes(parts):
    return tuple(parts.count(t) for t in range(sum(parts)+1))


def decoder(h, prompt, bound=100):
    """Fixed ReLU network for bounded prompts, one coordinate per profile."""
    acc = 0
    for target, val in prompt.items():
        assert abs(val) <= bound and sum(h) == sum(target)
        indicator = relu(1 - sum(relu(v-a) for v, a in zip(h, target)))
        offset = bound * (indicator-1)
        acc += relu(val + offset) - relu(-val + offset)
    return acc


def test_circuit():
    n, m = 9, 3
    profiles = list(sizes(n,m))
    assert len(profiles) == 12
    prompt = {hist_of_sizes(s):sum(comb(t,3) for t in s) for s in profiles}
    # Check each possible selector output against each coordinate basis prompt.
    for a in prompt:
        for b in prompt:
            p = {t:int(t == b) for t in prompt}
            assert decoder(a,p) == int(a == b)
    # Profiles fully determine the decoder. Cache its output, not the labels.
    outputs = {h:decoder(h,prompt) for h in prompt}
    modes = defaultdict(Counter)
    for row in product(range(m), repeat=n):
        pairs = sum(i == j for i,j in combinations(row,2))
        triples = sum(i == j == k for i,j,k in combinations(row,3))
        assert outputs[profile_from_items(row,m)] == triples
        modes[pairs][triples] += 1
    best = sum(max(v.values()) for v in modes.values())
    assert best == 17037
    print(f'Anchored  {m**n}/{m**n}     Pair-total optimum  {best}/{m**n}')
    print('Ambiguous pair totals and frequencies of the true triple counts')
    for k in sorted(modes):
        if len(modes[k]) > 1:
            print(k, dict(sorted(modes[k].items())))


def test_orders():
    for k in range(1,11):
        a,b = ([j+1 for j in range(i,k+2,2) for _ in range(comb(k+1,j))]
               for i in (0,1))
        assert len(a) == len(b) == 2**k
        assert sum(a) == sum(b) == (k+3)*2**(k-1)
        for j in range(1,k+1):
            assert sum(x**j for x in a) == sum(x**j for x in b)
        assert (sum(comb(x,k+1) for x in a) - sum(comb(x,k+1) for x in b)
                == (-1)**(k+1))
    print('Order witnesses  k = 1 through 10')
    for n in range(1,31):
        # m = n with empty bins covers every positive partition at this N.
        # Compute the *least* moment order separating all these profiles.
        rows = [tuple(x for x in t if x) for t in sizes(n,n)]
        seen = [() for _ in rows]
        for j in range(1, int(2*sqrt(n))+1):
            seen = [v+(sum(t**j for t in s),) for v,s in zip(seen, rows)]
            if len(set(seen)) == len(rows):
                break
        assert len(set(seen)) == len(rows)
        if n in [6,9,12,15,20,25,30]:
            print(f'N = {n:2d}   profiles = {len(rows):4d}   least order = {j}')


def partitions(n):
    """Restricted-growth strings label set partitions canonically."""
    if n == 1:
        yield (0,)
    else:
        for row in partitions(n-1):
            for i in range(2+max(row)):
                yield row+(i,)


def test_triples():
    for n in range(4,10):
        triples = list(combinations(range(n),3))
        tables = Counter(tuple(len({row[i],row[j],row[k]}) == 2
                               for i,j,k in triples) for row in partitions(n))
        assert tables[(False,)*len(triples)] == 2
        ambiguous = [c for t,c in tables.items() if any(t) and c > 1]
        assert ambiguous == ([3] if n == 4 else [])
        print(f'Triple marks n = {n}   partitions = {sum(tables.values()):5d}'
              f'   distinct tables = {len(tables):5d}')


def test_square():
    for q in range(2,33):
        L = log2(q)
        assert all(u >= target for u,target in
                   [(2*q,q),(q*q+1,q*q),(2*q*q,1)])
        assert (2*L+2 < 2*sqrt(2)*L) == (q >= 6)
    eps = [[0,1],[-1,0]]
    for a,b,c,d in product(range(2), repeat=4):
        assert (a==c)*(b==d) == (a==d)*(b==c) + eps[a][b]*eps[c][d]
    print('Square inequality checked for q = 2 through 32 and q = 2 identity')
    for s in range(2,21):
        for d in (1,2,3):
            # At a cell center the two signed distance functions differ
            # by twice the proposed error radius and have zero samples.
            point = [0.5/s]*d
            dist = min(sqrt(sum((x-v/s)**2 for x,v in zip(point,vertex)))
                       for vertex in product([0,1],repeat=d))
            assert isclose(dist, sqrt(d)/(2*s))
    print('Grid center equality for 2–20 intervals and dimensions 1, 2 and 3')


def ranks(rows):
    """Projection formula only for the code examples, up to symbol renaming."""
    def size(mask):
        return len({tuple(v for i,v in enumerate(row) if mask & 1<<i)
                    for row in rows})
    return tuple(size(mask)*size(15-mask)//len(rows) for mask in range(1,8))


def transitions(rows):
    def relative(col):
        f = [{row[0]:row[col] for row in rows if row[1] == y} for y in (0,1)]
        inv = {v:k for k,v in f[1].items()}
        return [inv[f[0][i]] for i in range(7)]
    f, g = relative(2), relative(3)
    power = list(range(7))
    for a in range(7):
        if power == g:
            return a
        power = [f[i] for i in power]
    raise ValueError('Outside the specified family')


def test_tables():
    # The HTML uses a different pseudorandom generator. This is a second run.
    rng = Random(140379)
    for a in (0,2,3):
        for _ in range(100):
            columns = [rng.sample(range(7),7) for _ in range(4)]
            rows = [tuple(c[v] for c,v in zip(columns,(x,y,(x+y)%7,(x+a*y)%7)))
                    for x,y in product(range(7), repeat=2)]
            rng.shuffle(rows)
            assert ranks(rows) == (7,7,49,7,49,49 if a else 7,7)
            assert transitions(rows) == a
    print('Shuffled code tables  300/300. All cut ranks tie for a = 2 and 3.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to keep all assertions enabled.')
    test_circuit()
    test_orders()
    test_triples()
    test_square()
    test_tables()
