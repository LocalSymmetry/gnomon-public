"""Independent Burnside calculation for the order counts. Standard library only.
Uses 15 bare kernels listed in exact.json. Does not import the certificate program.
"""
import json
from collections import Counter
from itertools import permutations,product,combinations_with_replacement as cwr
from functools import lru_cache
from pathlib import Path
d=json.loads(Path('exact.json').read_text())

def cycles(p):
    used=set()
    for i in range(len(p)):
        if i not in used:
            cycle=[]
            while i not in used:
                used.add(i)
                cycle.append(i)
                i=p[i]
            yield cycle

def symmetries(b,E):
    loops=[i for i,(a,z) in enumerate(E) if a==z]
    for p in permutations(range(b)):
        choices=[[j for j,f in enumerate(E) if sorted((p[a],p[z]))==f] for a,z in E]
        for pi in product(*choices):
            if len(set(pi))<len(pi):continue
            for rev in product((0,1),repeat=len(loops)):
                flips=[p[x]>p[y] for x,y in E]
                for i,r in zip(loops,rev):flips[i]=r
                yield p,pi,flips

@lru_cache(None)
def options(mode,isloop,reverse):
    opts=Counter()
    for t in range(2 if isloop else 0,12):
        if mode=='core':
            opts[t,t//4]+=1
        elif mode=='zero':
            if t<=1:opts[t,0]+=1
        else:
            for k in range(3):
                for sub in cwr(range(t),k):
                    if reverse and sub!=tuple(t-1-i for i in sub[::-1]):continue
                    seq=(-1,)+sub+(t,)
                    if all(y-x<=4 for x,y in zip(seq,seq[1:])):opts[t,k]+=1
    return opts

def fixed(mode,b,E,p,pi,flips):
    # State: vertices before leaves, used leaf budget, used length-one endpoint pairs.
    states=Counter({(b,0,0):1})
    if mode=='marks':
        for cycle in cycles(p):
            m=len(cycle)
            ns=Counter()
            for (n,k,mask),count in states.items():
                for cost in range(0,3-k,m):ns[n,k+cost,mask]+=count
            states=ns
    for cy in cycles(pi):
        m=len(cy)
        x,y=E[cy[0]]
        rev=sum(flips[i] for i in cy)%2
        opts=options(mode,x==y,rev)
        bits={1<<(E[i][0]*4+E[i][1]) for i in cy}
        bad=len(bits)<m
        used=sum(bits)
        ns=Counter()
        for (n,k,mask),count in states.items():
            for (t,cost),weight in opts.items():
                if k+m*cost>2 or (t==0 and (bad or mask&used)):continue
                ns[n+t*m,k+m*cost,mask if t else mask|used]+=weight*count
        states=ns
    out=Counter()
    for (n,k,mask),count in states.items():
        if mode=='marks' and k==0:continue
        key=0 if mode=='core' else (k,n+k)
        out[key]+=count
    return out

groups=[]
total=Counter()
for b,E,want in d['kernels']:
    group=list(symmetries(b,E))
    groups.append(len(group))
    for mode in ('core','zero','marks'):
        raw=Counter()
        for p,pi,flips in group:
            raw.update(fixed(mode,b,E,p,pi,flips))
        assert all(v%len(group)==0 for v in raw.values())
        counts={k:v//len(group) for k,v in raw.items()}
        if mode=='core':assert counts[0]==want
        total.update(counts)
expected={(0,int(n)):v for n,v in d['leafless'].items()}
for label,row in d['by_order'].items():
    expected[int(label[0]),int(label.split('=')[1])]=row['placements']
assert total.pop(0)==d['cores']
assert dict(total)==expected
print('Group sizes',groups,'sum',sum(groups))
print('Core and individual placement totals agree in all',len(expected),'cells.')
for k in range(3):print(k,sorted((n,c) for (j,n),c in total.items() if j==k))

