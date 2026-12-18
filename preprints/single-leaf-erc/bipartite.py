"""Uncolored pairs with a bipartite restoring cycle hiding the marked root."""
import networkx as nx
from itertools import combinations
from networkx.algorithms.isomorphism import GraphMatcher

def make(n=3):
    # U and L represent the source and target copies.
    H=nx.Graph()
    H.add_edges_from((f'U{i}',f'U{(i+1)%n}') for i in range(n))
    H.add_edges_from(combinations([f'V{j}' for j in range(4)],2))
    for i in range(n):
        H.add_edge(f'U{i}',f'L{i}')
        for a in (-1,1):
            H.add_edges_from([(f'P{i}:{a}',q) for q in (f'U{i}',f'L{(i+a)%n}',f'W{a}')])
    for j in range(4):
        H.add_edges_from([(f'E{j}',q) for q in (f'V{j}',f'V{(j+1)%4}',f'W{(-1)**j}')])
    C=H.copy()
    C.add_edges_from([('y','U0'),('y','V0'),('z','U1'),('z','V1')])
    return H,C

def automorphisms(C):
    return list(GraphMatcher(C,C).isomorphisms_iter())

def counts(L,R):
    # Exact multiset intersection, with one matching per occurrence.
    R=R[:]
    for F in L:
        for t,H in enumerate(R):
            if nx.is_isomorphic(F,H):
                R.pop(t)
                break
    return len(L)-len(R)

def deck(C,u):
    G=C.copy()
    G.add_edge(u,'x')
    piles={name:[] for name in ('leaf','marked','mixed','internal')}
    for e in G.edges():
        F=G.copy()
        F.remove_edge(*e)
        kind=('leaf' if 'x' in e else 'marked' if u in e
              else 'mixed' if 'y' in e or 'z' in e else 'internal')
        piles[kind].append(F)
    return G,piles

def verify():
    H,C=make()
    K=C.copy()
    K.remove_node('z')
    print('orders and sizes H K C',[(len(F),F.size()) for F in (H,K,C)])
    autos=automorphisms(H)
    orders=[len(autos),len(automorphisms(K)),len(automorphisms(C))]
    print('aut orders H K C',orders)
    assert orders==[24,2,1]
    S=frozenset(C['y'])
    T=frozenset(C['z'])
    Ts=set()
    for g in autos:
        R=frozenset(g[i] for i in S)
        Q=frozenset(g[i] for i in T)
        if R==S: Ts.add(Q)
        if Q==S: Ts.add(R)
    # Independent restoring-pair enumeration in the smaller degree-use slice.
    # Adding z must promote exactly two degree-five vertices.
    restored=set()
    for i,j in combinations([v for v in K if K.degree(v)==5],2):
        D=K.copy()
        D.add_edges_from([('z',i),('z',j)])
        if nx.is_isomorphic(D,C):
            restored.add(frozenset((i,j)))
    assert Ts==restored=={frozenset((i,j)) for i in ('U1','U2') for j in ('V1','V3')}
    print('restoring pairs',sorted(sorted(q) for q in Ts))
    G,L=deck(C,'z')
    J,R=deck(C,'y')
    assert not nx.is_isomorphic(G,J)
    print('parent order and size',len(G),G.size())
    print('isomorphic parents',False)
    for b in L:
        assert len(L[b])==len(R[b])
        score=counts(L[b],R[b])
        print(b,score,'of',len(L[b]),'cards match')
        if b=='internal':
            assert score<len(L[b])
        else:
            assert score==len(L[b])
if __name__=='__main__':
    verify()
