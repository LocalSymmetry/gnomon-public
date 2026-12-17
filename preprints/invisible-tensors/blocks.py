"""Independent signed block ranks for the star-filtered four-, five- and six-edge problems."""
from small import types,P
from math import comb
from collections import Counter
import numpy as np

def block(G,E,n):
    k=n//2
    b={e:1<<i for i,e in enumerate(E)}
    perm=[]
    for i in range(k):
        a=2*i
        g=[j^1 if j//2==i else j for j in range(n)]
        perm.append([b[tuple(sorted((g[u],g[v])))] for u,v in E])
    def move(x,act):
        r=0
        while x:
            bit=x&-x
            r|=act[bit.bit_length()-1]
            x^=bit
        return r
    def orbits(pop):
        out={}
        for x in sorted(pop):
            if x in out:continue
            vals=[x]
            for p in perm:vals += [move(y,p) for y in vals]
            for i,y in enumerate(vals):
                if y not in out:out[y]=(x,i)
            yield vals
        assert len(out)==len(pop)
    g_orb=list(orbits(G))
    def faces(x):
        while x:
            b=x&-x
            yield b
            x^=b
    Q={x^b for x in G for b in faces(x)}
    q_orb=list(orbits(Q))
    qrep={z[0] for z in q_orb}
    dims=[];null=[]
    for h in range(k+1):
        signs=[(-1)**((j&((1<<h)-1)).bit_count()) for j in range(1<<k)]
        cols=0
        mat={}
        for orbit in g_orb:
            if any(s<0 and v==orbit[0] for v,s in zip(orbit,signs)):continue
            for x,s in dict(zip(orbit,signs)).items():
                for w in faces(x):
                    y=x^w
                    if y in qrep:mat.setdefault(y,Counter())[cols]+=s
            cols+=1
        assert len(mat)<10000 and cols<2500
        # Sparse relations before dense vector reductions. Intermediates < P**2 + P.
        piv={}
        for row in sorted(mat.values(),key=len):
            z=np.zeros(cols,dtype=np.int64)
            for i,t in row.items():z[i]=t%P
            while True:
                idx=z.nonzero()[0]
                if not len(idx):break
                i=int(idx[0])
                if i not in piv:
                    piv[i]=z*pow(int(z[i]),-1,P)%P
                    break
                z=(z-piv[i]*int(z[i]))%P
        dims.append(cols)
        null.append(cols-len(piv))
    assert sum(comb(k,i)*d for i,d in enumerate(dims))==len(G)
    return dims,null,sum(comb(k,i)*d for i,d in enumerate(null))

if __name__=='__main__':
    for m in range(4,7):
        for n in range(4,4*m//3+1):
            groups,E=types(n,m)
            for D,G in sorted(groups.items()):
                dims,null,total=block(G,E,n)
                print(m,n,''.join(map(str,D)),len(G),dims,null,total,flush=True)
