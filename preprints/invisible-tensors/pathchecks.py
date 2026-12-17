"""Independent checks of the two exceptional path calculations."""
from itertools import permutations,combinations
from collections import Counter,defaultdict
from math import comb
from small import P
import numpy as np

def rank_mod(H):
    # Reduced row echelon over the prime P.
    n,m=H.shape
    i=0
    for j in range(m):
        ids=H[i:,j].nonzero()[0]
        if not len(ids):continue
        l=i+int(ids[0])
        H[[i,l]]=H[[l,i]]
        H[i]=H[i]*pow(int(H[i,j]),-1,P)%P
        ids=H[:,j].nonzero()[0]
        ids=ids[ids!=i]
        H[ids]=(H[ids]-H[ids,j,None]*H[i])%P
        i+=1
    return i

def path(w):
    return frozenset(tuple(sorted(e)) for e in zip(w,w[1:]))

def sign(w):
    return (-1)**sum(x>y for x,y in combinations(w,2))

def local():
    V=range(5)
    PP={path(w):w for w in permutations(V)}
    assert len(PP)==60
    faces=defaultdict(list)
    for j,(G,w) in enumerate(PP.items()):
        for e in G:faces[G-{e}].append(j)
    A=[]
    # Columns: 60 labeled order-five paths (unnormalized), then 5 h values.
    for face,indices in faces.items():
        row=[0]*65
        for i in indices:row[i]=1
        if len(indices)==2:
            x,=set(V)-{u for e in face for u in e}
            z=next(w for w in permutations(set(V)-{x}) if path(w)==face)
            row[60+x]=-sign((x,)+z)
        else:assert len(indices)==4
        A.append(row)
    A=np.array(A,dtype=np.int64)
    for x in V:
        h=[int(j==x) for j in V]
        f=[sign(w)*(-1)**w.index(x) for w in PP.values()]
        assert (A@np.array(f+[2*t for t in h])==0).all()
    rank=rank_mod(A)
    assert rank==60
    print('five-path local matrix',A.shape,'rank',rank,'global dimension',comb(9,4)*5//2)

def foursets():
    V=frozenset(range(12))
    W={frozenset(w):i for i,w in enumerate(combinations(V,4))}
    rows=[]
    for R,i in W.items():
        if 0 not in R:continue
        for a in combinations(V-R,4):
            S=frozenset(a)
            if min(V-R) not in S:continue
            U=V-R-S
            rows.append((i,W[S],W[U]))
    mat=np.zeros((len(rows),len(W)),dtype=np.int64)
    mat[np.arange(len(rows))[:,None],np.array(rows)]=1
    vec=np.array([[int(j in w)-int(11 in w) for j in range(11)] for w in W],dtype=np.int64)
    assert (mat@vec==0).all()
    assert rank_mod(vec.copy())==11
    rank=rank_mod(mat)
    print('eight plus four fusion matrix',mat.shape,'rank',rank,'kernel',len(W)-rank)
    assert len(W)-rank==11
if __name__=='__main__':local();foursets()
