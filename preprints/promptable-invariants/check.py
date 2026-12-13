"""Finite cross-checks. No packages, external inputs, or network required."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random
from triple_code import decode, encode


def partitions(n):
    if n == 1:
        yield (0,)
        return
    for p in partitions(n-1):
        for x in range(max(p)+2):
            yield p+(x,)


def oracle(p):
    # A separate formula in terms of the equality graph.
    return tuple(int((i==j)+(i==k)+(j==k)==1) for i,j,k in combinations(p,3))


def packed(t):
    return sum(v << i for i,v in enumerate(t))


def distance_test(n, words):
    masks = [packed(t) for t in words]
    counts = Counter((x^y).bit_count() for x,y in combinations(masks,2))
    d = min(counts)
    assert d == (2 if n==5 else n-2)
    if n >= 7:
        minimum = {tuple(sorted((x,y))) for x,y in combinations(masks,2)
                   if (x^y).bit_count()==d}
        predicted = set()
        for a,b in combinations(range(n),2):
            for p in partitions(n-2):
                q = iter(p)
                r = [-1 if i in (a,b) else next(q) for i in range(n)]
                x = packed(oracle(r))
                r[b] = -2
                predicted.add(tuple(sorted((x,packed(oracle(r))))))
        assert minimum == predicted
    print(f'n={n}  codewords={len(masks)}  distance={d}  nearest pairs={counts[d]}')


def perturb(word, erasures, flips):
    msg=list(word)
    for i in flips:
        msg[i] ^= 1
    for i in erasures:
        msg[i]=None
    return msg


def check(n, word, r, f):
    recovered=decode(n,perturb(word,r,f))
    assert recovered is not None and oracle(recovered)==word
    if not any(word):
        assert recovered == tuple(range(n))


def exhaustive_six(words):
    # All legal mixtures at distance four: r<=3 with zero flips,
    # or r<=1 with one flip. Missing positions and flips are disjoint.
    cases=0
    indices=range(20)
    for word in words:
        for e in (0,1):
            for flips in combinations(indices,e):
                available=[i for i in indices if i not in flips]
                for r in range(4-2*e):
                    for holes in combinations(available,r):
                        check(6,word,holes,flips)
                        cases+=1
    assert cases==202*(sum(comb(20,r) for r in range(4))+20*20)
    print('n=6  exhaustive error and erasure cases:',cases)


def stress():
    rng=Random(516073)
    cases=0
    for n in (7,8,9,12,16):
        for trial in range(120):
            m=rng.randint(1,n)
            row=tuple(rng.randrange(m) for _ in range(n))
            word=oracle(row)
            e=rng.randint(0,(n-3)//2)
            r=n-3-2*e
            indices=rng.sample(range(len(word)),r+e)
            check(n,word,indices[:r],indices[r:])
            cases+=1
        # Erase an entire pair star or corrupt its cheapest half.
        star=[i for i,t in enumerate(combinations(range(n),3)) if t[:2]==(0,1)]
        zero=oracle(tuple(range(n)))
        assert decode(n,perturb(zero,star,())) is None
        if len(star)%2==0:
            assert decode(n,perturb(zero,(),star[:len(star)//2])) is None
    print('Seeded boundary cases:',cases)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not disable assertions')
    for n in range(5,9):
        words=Counter()
        for p in partitions(n):
            t=oracle(p)
            assert t==encode(p)
            words[t]+=1
        assert words[(0,)*comb(n,3)]==2
        assert sum(words.values())==len(words)+1
        distance_test(n, words)
        if n==6:
            six=words
    stress()
    exhaustive_six(six)
