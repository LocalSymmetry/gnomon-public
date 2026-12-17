"""Exact signed support at six edges and seven vertices."""
from itertools import permutations
from collections import Counter

def orbit(lengths):
    edges=[]
    n=1+sum(lengths)
    i=1
    for l in lengths:
        edges.append((0,i))
        edges.extend((j,j+1) for j in range(i,i+l-1))
        i+=l
    f={}
    for p in permutations(range(n)):
        image=frozenset(tuple(sorted((p[a],p[b]))) for a,b in edges)
        sign=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        assert f.setdefault(image,sign)==sign
    return f

def deck(f):
    D=Counter()
    for G,c in f.items():
        for e in G:D[G-{e}]+=c
    return {x:y for x,y in D.items() if y}

if __name__=='__main__':
    for a,b in [((1,2,3),(2,2,2))]:
        A,B=orbit(a),orbit(b)
        X,Y=deck(A),deck(B)
        print(a,len(A),Counter(X.values()),b,len(B),Counter(Y.values()))
        assert X.keys()==Y.keys()
        D=Counter((X[g],Y[g]) for g in X)
        print('card weights',D)
        k=next(iter(X))
        assert all(X[g]*Y[k]==Y[g]*X[k] for g in X)
        print('coefficients',Y[k],-X[k])
