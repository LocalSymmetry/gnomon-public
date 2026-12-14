"""Independent generation of trees with equal rooted halves. Include ALL rivals
from a connected leaf card, so the rivals need not themselves be symmetric."""
from bound import select
from census import code
import networkx as nx
from collections import Counter
import sys

def symmetric(m):
    seen=set()
    for t in nx.nonisomorphic_trees(m):
        for r in t:
            def rooted(i,p):return '('+''.join(sorted(rooted(v,i) for v in t[i] if v!=p))+')'
            k=rooted(r,-1)
            if k in seen:continue
            seen.add(k)
            h=nx.Graph()
            h.add_edges_from(t.edges())
            h.add_edges_from((i+m,j+m) for i,j in t.edges())
            h.add_edge(r,r+m)
            yield h

def check(m):
    c=Counter()
    for h in symmetric(m):
        cards,(kind,pick)=select(h)
        c[kind]+=1
        x=next(i for i in pick if len(h[i])==1)
        a=[list(h[i]) for i in range(2*m)]
        known={code(a,0)}
        parent,=a[x]
        a[parent].remove(x)
        for v in h:
            if v in (x,parent):continue
            a[x]=[v]
            a[v].append(x)
            k=code(a,0)
            if k not in known:
                known.add(k)
                c['rivals']+=1
                def realizes(f):
                    for j,ns in enumerate(a):
                        if len(ns)==len(f) and tuple(sorted(code(a,i,j) for i in ns))==f:
                            return True
                    return False
                if all(realizes(cards[w]) for w in pick if w!=x):
                    c['fail']+=1
                    if c['fail']<=3:print("rival",m,kind,k,flush=True)
            a[v].pop()
    print(2*m,*(c[key] for key in ('path','equalFork','equalStem','rivals','fail')),flush=True)
if __name__=='__main__':
    print("order path equalFork equalStem rivals fail")
    for m in range(2,1+int(sys.argv[1] if len(sys.argv)>1 else 12)):check(m)
