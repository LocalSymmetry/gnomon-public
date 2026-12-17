"""Weak ReLU on all sign probes. Python 3.10+, NumPy for the direct SVD check."""
from fractions import Fraction as F
from math import comb as C, sqrt
import numpy as np

def predicted(d,e,b):
    # Eigenvalues times sqrt(d) of the matrix divided by 2**d.
    m=d//2
    p=F(C(d,m),2**d)
    a=[F((-1)**j*C(m,j),C(d,2*j)) for j in range(m+1)]
    lam=[(1-e/2)*b + e/2*p*(d+b), (1-e/2)+e/2*b*p]
    for k in range(2,d+1):
        j=k//2
        lam.append(e/2*p*(b*a[j] if k%2 else a[j-1]+(b-1)*a[j]))
    return lam

def exact(d,e,b):
    vals=[(1-e)*z + e*max(0,z) for z in (d-2*i+b for i in range(d+1))]
    # i negatives within the chosen monomial, j negatives in the complement.
    return [sum((-1)**i*C(k,i)*C(d-k,j)*vals[i+j]
                for i in range(k+1) for j in range(d-k+1))/2**d
            for k in range(d+1)]

def direct(d,e,b,lam):
    N=2**d
    X=1.0-2*((np.arange(N)[:,None]>>np.arange(d))&1)
    Z=(X@X.T+float(b))/sqrt(d)
    M=((1-float(e))*Z+float(e)*np.maximum(Z,0))/N
    sv=np.linalg.svd(M,compute_uv=False)
    want=sorted([abs(float(v))/sqrt(d) for k,v in enumerate(lam)
                 for _ in range(C(d,k))],reverse=True)
    return max(abs(sv-want))

def main():
    checks,models,svds,worst=0,0,0,0
    for d in range(4,65,2):
        m=d//2
        for e in [F(0),F(1,100),F(1)]:
            for b in [F(0),F(1,100),F(1,2),F(1)]:
                v=predicted(d,e,b)
                assert exact(d,e,b)==v,(d,e,b)
                checks+=len(v)
                models+=1
                rank=sum(C(d,k) for k,z in enumerate(v) if z)
                target=(d+int(b>0)) if not e else (2**d if b else 2**(d-1)+d)
                assert rank==target
                if b and e:
                    r=m//2
                    assert min(map(abs,v))==e*b/2*F(C(d,m),2**d)*F(C(m,r),C(d,2*r))
                if d<=8:
                    err=direct(d,e,b,v)
                    worst=max(worst,err)
                    svds+=1
    assert worst<1e-12
    print(f'{models} matrices, {checks} signed coefficients checked exactly')
    print(f'{svds} direct SVDs, maximum absolute error {worst:.3g}')
    print('d=12  eps bias    rank   >=1e-3 >=1e-5 >=1e-7   min gain')
    d=12
    for e,b in [(0,0),(0,1),(.01,0),(.01,.01),(.01,.5),(.01,1),(1,0),(1,1)]:
        v=predicted(d,F(str(e)),F(str(b)))
        g=[abs(float(z))/sqrt(d) for z in v]
        counts=[sum(C(d,k) for k,z in enumerate(g) if z and z>=t)
                for t in (0,1e-3,1e-5,1e-7)]
        print(f'{e:9g} {b:4g}', *(f'{c:6d}' for c in counts),f'{min(g):.6g}')
    print('d=12 eps=0.01 bias=1, per-degree normalized gains')
    for k,z in enumerate(predicted(12,F(1,100),F(1))):
        print(k,C(12,k),f'{float(z)/sqrt(12):.8g}')
if __name__=='__main__':
    main()
