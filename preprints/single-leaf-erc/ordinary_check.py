"""Replay ordinary-mark arguments using exact, uncolored graph checks."""
from collections import Counter
from itertools import combinations
import networkx as nx

def profile(F):
    return sorted(dict(F.degree()).values())

def parent(C,v):
    G=C.copy()
    G.add_edge(v,-1)
    return G

def corepair(F):
    x,=[i for i in F if F.degree(i)==1]
    w,=F[x]
    C=F.copy()
    C.remove_node(x)
    return C,w

def matching_repairs(C,v,G,D):
    target=profile(G)
    nbr=sorted(C.degree(i) for i in C[v])
    for a,b in nx.non_edges(D):
        F=D.copy()
        F.add_edge(a,b)
        if profile(F)!=target:
            continue
        K,w=corepair(F)
        if K.degree(w)!=C.degree(v) or sorted(K.degree(i) for i in K[w])!=nbr:
            continue
        if nx.is_isomorphic(K,C):
            yield a,b,F

def atlas(c):
    for C in nx.graph_atlas_g():
        if len(C)<3 or not nx.is_connected(C) or min(profile(C))<2:
            continue
        B={i for i in C if C.degree(i)==2}
        H=C.subgraph(set(C)-B)
        d=set(profile(H))
        independent=not C.subgraph(B).number_of_edges()
        gap=all(j-1 not in d for j in d)
        for v in H:
            G=parent(C,v)
            if not H.degree(v):
                c['isolated marks']+=1
                for a in C[v]:
                    s,=set(C[a])-{v}
                    D=G.copy()
                    D.remove_edge(v,a)
                    c['mark transfer cards']+=1
                    seen=False
                    for i,j,F in matching_repairs(C,v,G,D):
                        if {i,j}=={v,a}:
                            seen=True
                            continue
                        assert -1 in {i,j}
                        t=i if j==-1 else j
                        assert t!=v and D.degree(t)==C.degree(v)
                        K,w=corepair(F)
                        assert w==s and all(K.degree(u)==2 for u in K[w])
                        assert {u for u in K if K.degree(u)>=3}==set(H)
                        assert K.subgraph(H).edges==H.edges
                        c['valid nonoriginal mark transfers']+=1
                    assert seen
                continue
            if not independent:
                continue
            for h in H[v]:
                if H.degree(h)-1 in d:
                    continue
                if C.degree(h)==3 and any(H.degree(i)-1 in d for i in H[h] if i!=v):
                    continue
                D=G.copy()
                D.remove_edge(v,h)
                n=0
                for i,j,F in matching_repairs(C,v,G,D):
                    n+=1
                    assert nx.is_isomorphic(F,G)
                    if {i,j}!={v,h}:
                        assert v in {i,j}
                        y=i if j==v else j
                        assert set(D[y])-{h}==set(D[h])-{y}
                        c['ordinary twin exchanges']+=1
                assert n>=1
                c['ordinary gap cards' if gap else 'ordinary local cards']+=1

def subdivision(F):
    C=nx.Graph()
    for a,b in F.edges():
        s=('sub',a,b)
        C.add_edges_from([(a,s),(s,b)])
    return C

def shape(G,r):
    if profile(G).count(1)!=1:
        return False
    C,v=corepair(G)
    if C.degree(v)!=r:
        return False
    if not set(profile(C))<={2,r,r+1}:
        return False
    return all((C.degree(i)==2)!=(C.degree(j)==2) for i,j in C.edges())

def cycles(c):
    for r0 in (3,4):
        A=nx.complete_graph(r0+2)
        A.remove_edge(0,1)
        for F in (A,nx.complete_bipartite_graph(r0,r0+1)):
            check_example(F,c)

def check_example(F,c):
    C=subdivision(F)
    r=min(profile(F))
    v,i=[a for a in F if F.degree(a)==r][:2]
    G=parent(C,v)
    assert shape(G,r)
    for a,b in combinations(C[i],2):
        P=G.copy()
        for old,new in ((a,-1),(b,a),(-1,b)):
            P.remove_edge(i,old)
            assert {t for t in P if P.degree(t)==1}=={old,new}
            allowed=[]
            for leaf in (old,new):
                for y in P:
                    if y==leaf or y in P[leaf] or P.degree(y)==1:
                        continue
                    Q=P.copy()
                    Q.add_edge(y,leaf)
                    if shape(Q,r):
                        allowed.append((leaf,y))
            assert set(allowed)=={(old,i),(new,i)},(P.edges,allowed,(old,i),(new,i))
            P.add_edge(i,new)
            c['unique nonoriginal exchanges allowed by the degree and bipartition tests']+=1
        assert P.edges==G.edges
        c['labeled returns after three steps']+=1

if __name__=='__main__':
    c=Counter()
    atlas(c)
    cycles(c)
    print('graph atlas through seven vertices and four subdivision examples')
    print(dict(c))
