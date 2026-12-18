"""Independent check from state words, without loading prior solvers."""
from pathlib import Path
from itertools import product, combinations
from math import comb, prod
from collections import Counter
import json

HERE=Path(__file__).resolve().parent
def archive():
    f=HERE/'blocks.json'
    if not f.exists(): f=HERE.parent/'2026-12-16_gnomon-iwsp-upgrade'/'blocks.json'
    return json.loads(f.read_text(encoding='utf8'))

def signals(blocks,choices):
    rows={}
    for b,i in zip(blocks,choices):
        lo,hi=b['range']
        word=b['local_layouts'][i]
        assert len(word)==26*(hi-lo+1)
        for j in range(lo,hi+1):
            rows[j]=word[(j-lo)*26:(j-lo+1)*26]
    def bit(i,j,z): return int(rows[i][j-1]==str(z))
    a,c,b,d=bit(1,5,0),bit(1,6,1),bit(18,7,7),bit(20,4,5)
    r=bit(6,4,7)
    A=a*c
    B=1-b*d
    H=bit(8,4,6)+bit(8,8,2)+bit(10,1,0)
    K=bit(7,7,7)+bit(17,2,7)
    return A,B,r,H,K,(a,c,b,d,r)

def check(D,A,B,r,H,K):
    assert D==A+B+r+2*H+3*K
    assert H in (0,1) and K in (0,1)
    # d=2. Only this one binary multiplier is required.
    g=A*(1-r)+r*(1-B)+H*B
    assert g in (0,1)
    m2=2*A+r+H+3*K+g*(-1-A+B+2*H)
    m3=A+K+g*(H-A)
    assert (m2,m3)==(comb(D,2),comb(D,3))
    h=A+B+r
    # d=3: g=A, use masked B and r*B. d=4: g=r, use masked A*(1-B).
    for ab,abr in [(A*B,A*(r*B)), (A*B,A*r-r*(A*(1-B)))]:
        assert m2==ab+r*(A+B)+H*(1+2*h)+3*K
        assert m3==abr+H*h+K
    p=[1-D+m2-m3,D-2*m2+3*m3,m2-3*m3,m3]
    assert p==[int(D==i) for i in range(4)]
    return g

def run(m):
    counts=Counter()
    mask=Counter()
    bs=m['blocks']
    def score(ids): return m['offset']+sum(b['local_scores'][i] for b,i in zip(bs,ids))
    for ids in product(*(range(len(b['local_layouts'])) for b in bs)):
        D=140-score(ids)
        if D>3: continue
        assert D>=0
        A,B,r,H,K,bits=signals(bs,ids)
        g=check(D,A,B,r,H,K)
        counts[140-D]+=1
        mask[g]+=1
    assert sum(counts.values())=={3:1068,6:524}[m['lag']]
    # Verify a common full 5-bit subcube. Every raw digit is constant
    # or a function of one bit. This implies the lower witnesses at once.
    T={}
    for ids in product(range(4),[0],[2,24],[1],range(4)):
        A,B,r,H,K,bits=signals(bs,ids)
        D=140-score(ids)
        assert D==A+B+r and H==K==0 and 0<=D<=3
        T[bits]=''.join(b['local_layouts'][i] for b,i in zip(bs,ids))
    assert len(T)==32
    for col in zip(*T.values()):
        assert any(len(set(zip((bits[i] for bits in T),col)))<=2 for i in range(5))
    def deficit(z): return z[0]*z[1]+1-z[2]*z[3]+z[4]
    def hist(fixed):
        return [sum((-1)**sum(z) for z in T if deficit(z)==d and
                    (fixed is None or z[4]==fixed)) for d in range(4)]
    u,v,w=hist(0),hist(1),hist(None)
    assert u==[-1,2,-1,0] and v==[0,1,-2,1] and w==[-1,3,-3,1]
    # If g misses two bits, mixed differences send F2+g F2 into span(1,g).
    # But the two target differences and 1 are independent.
    for i,j in combinations(range(5),2):
        diffs=set()
        for z in product((0,1),repeat=3):
            def term(x,y):
                a=list(z)
                a.insert(i,x)
                a.insert(j,y)
                return deficit(a)
            diffs.add(tuple(sum((-1)**(x+y)*comb(term(x,y),k) for x,y in product((0,1),repeat=2)) for k in (2,3)))
        assert any((x-u)*(b-v)!=(y-v)*(a-u) for (u,v),(x,y),(a,b) in combinations(diffs,3))
    return dict(lag=m['lag'],score_counts=dict(sorted(counts.items())),binary_mask=dict(mask),
                lower_witnesses=[u,v,w],two_coordinate_obstructions=10)

if __name__=='__main__':
    if not __debug__: raise SystemExit('Run with assertions enabled')
    print(json.dumps([run(m) for m in archive()],indent=2))
