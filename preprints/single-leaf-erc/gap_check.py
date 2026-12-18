"""Check all possible completions of the selected card, without a second deck."""
from collections import Counter
from itertools import combinations
import networkx as nx

def profile(F):
    return sorted(dict(F.degree()).values())

def test_card(C,v,p,h,kind,c):
    G=C.copy()
    x=-1
    G.add_edge(v,x)
    D=G.copy()
    D.remove_edge(p,h)
    hist=profile(G)
    pair=sorted(C.degree(i) for i in C[v])
    c[kind+' cards']+=1
    n=0
    for a,b in nx.non_edges(D):
        F=D.copy()
        F.add_edge(a,b)
        if profile(F)!=hist:
            continue
        leaf,=[i for i in F if F.degree(i)==1]
        w,=F[leaf]
        core=F.copy()
        core.remove_node(leaf)
        if sorted(core.degree(i) for i in core[w])!=pair:
            continue
        if not nx.is_isomorphic(core,C):
            continue
        n+=1
        c['candidate repairs']+=1
        assert nx.is_isomorphic(F,G),(C.edges,v,p,h,a,b)
        if {a,b}!={p,h}:
            c[kind+' alternative repairs']+=1
            if kind!='isolated':
                assert p in {a,b}
                y=a if b==p else b
                assert set(D[y])-{h}==set(D[h])-{y}
                c['twin swaps']+=1
    assert n>=1

def test():
    c=Counter()
    for C in nx.graph_atlas_g():
        if len(C)<3 or not nx.is_connected(C) or min(profile(C))<2:
            continue
        B={i for i in C if C.degree(i)==2}
        if not B or C.subgraph(B).number_of_edges():
            continue
        H=C.subgraph(set(C)-B)
        degrees=set(profile(H))
        gap=all(d-1 not in degrees for d in degrees)
        c['eligible cores']+=1
        if gap: c['gap cores']+=1
        for v in B:
            for p in C[v]:
                q,=set(C[v])-{p}
                if C.degree(p)==C.degree(q)+1:
                    continue
                if H.degree(p)==0:
                    if gap and C.degree(p)<=C.degree(q):
                        ys=set(C[p])-{v}
                        cut={y for y in ys if q not in C[y]} or ys
                        for y in cut:
                            test_card(C,v,p,y,'isolated',c)
                    continue
                for h in H[p]:
                    if H.degree(h)-1 in degrees:
                        continue
                    if C.degree(h)==3 and any(H.degree(i)-1 in degrees for i in H[h] if i!=p):
                        continue
                    test_card(C,v,p,h,'gap' if gap else 'local',c)
    print('connected uncolored graph atlas through seven vertices')
    print(dict(c))
if __name__=='__main__':
    test()
