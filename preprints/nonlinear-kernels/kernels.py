"""Probe classification, optimal correlations and coded sensing. Python 3.10+, NumPy, SciPy."""
import itertools as it
import math
import numpy as np
from scipy.special import expit, ndtr
from scipy.linalg import svdvals

def rank_test(X,seed,targets):
    """Rows are sampled ridge functions, without a free output intercept."""
    g=np.random.default_rng(seed)
    n=1536
    def samples():
        return (g.normal(size=(n,X.shape[1]))*g.choice([.3,1.,3.],(n,1)))@X.T
    z,v=samples(),samples()
    h=g.normal(size=(n,1))*2
    relu=lambda a:np.maximum(a,0)
    silu=lambda a:a*expit(a)
    y=silu(z)
    split=np.hstack((relu(X),relu(-X)))
    matrices={'linear':z,'square':z*z,'ReLU':relu(z),'tanh':np.tanh(z),
      'sigmoid':expit(z),'SiLU':y,'GELU':z*ndtr(z),'softplus':np.logaddexp(0,z),
      'SwiGLU':v*y,'paired':np.vstack([y,v*y]),'exp':np.exp(z/4),
      'ELU':np.where(z<0,np.expm1(z),z),'shift_relu':relu(z+.5),
      'shift_silu':silu(z+.5),'double_silu':silu(h*y),'double_relu':relu(h*relu(z)),
      'split_relu':relu(g.normal(size=(n,split.shape[1]))@split.T)}
    print('states',len(X),'  prediction  observed(1e-10,1e-12)')
    for (name,M),r in zip(matrices.items(),targets,strict=True):
        a=svdvals(M)
        ranks=[int((a>a[0]*cut).sum()) for cut in [1e-10,1e-12]]
        print(f'{name:13} {r:2}',*ranks)
        assert ranks==[r,r],name
    both=np.vstack([y,y*X[:,0]])
    vals=svdvals(both)
    assert (vals>1e-10*vals[0]).sum()==len(X)-int((X==0).all(axis=1).any())
    print('SiLU plus first-coordinate multiplier', (vals>1e-10*vals[0]).sum())
    if X.shape[1]==6:
        parity=X[:,:3].prod(axis=1)
        z12=X[:,0]+X[:,1]
        score=np.mean(parity*X[:,2]*silu(z12))
        assert max(abs(y@parity/len(X)))<1e-12
        assert abs(score-np.tanh(1)/2)<1e-13
        print('3-sign witness, single multiplied gate',score)
    if X.shape[1]==1:
        # Sorted inputs -2,-1,0,1,2. Realize both directions of the distinction.
        for w in (np.array([-1,2,0,0,0]),np.array([-1,2,0,-2,1])):
            scores=[np.max(abs(matrices[name]@w)) for name in ('ReLU','SiLU','GELU','SwiGLU')]
            print('witness',w.tolist(),'max responses',np.round(scores,6))
            assert scores[0]<1e-10 and scores[-1]>1e-3
            if w[-1]: assert max(scores[1:3])<1e-10
            else: assert min(scores[1:3])>1e-3

def optimal():
    count=0
    for k in range(2,13):
        vals=np.arange(k+1)*(-2)+k
        terms=[(-1)**i*math.comb(k,i) for i in range(k+1)]
        peak=math.comb(k-2,(k-2)//2)
        assert abs(np.dot(terms,np.maximum(vals+k%2,0)))==2*peak
        if k>7: continue
        X=np.array(list(it.product((-1,1),repeat=k)))
        par=X.prod(axis=1)
        # Input sign flips/permutation preserve absolute correlations.
        for w in it.combinations_with_replacement(range(1,5),k):
            z=X@w
            for b in np.unique(-z):
                s=int(par@np.maximum(z+b,0))
                assert k*s*s<=4*peak*peak*sum(t*t for t in w)
                count+=1
    print('optimal hinge: equal weights k=2..12, integer-grid breakpoints',count)

def coding():
    # 18 distinct syndrome columns of XOR zero, spanning five dimensions.
    cols=list(range(1,15))+[16,17,18,28]
    piv=[1,2,4,8,16]
    free=[h for h in cols if h not in piv]
    assert len(free)==13 and np.bitwise_xor.reduce(cols)==0
    # Variable sign c is the first free bit. The other bits are c xor a_i.
    query={free[0]:0,**{col:1<<i for i,col in enumerate(free[1:])}}
    for p in piv: query[p]=int(np.bitwise_xor.reduce([query[h] for h in free if h&p]))
    d=12
    ids=np.arange(1<<d)
    par=np.array([1-2*(x.bit_count()%2) for x in range(1<<d)])
    e=.01
    W=np.array([[(1 if not h&(1<<i) else -1) for i in range(d)] for h in map(query.get,cols)])
    X=np.array([[(1 if not j&(1<<i) else -1) for i in range(d)] for j in ids])
    Z=(W@X.T+1)/math.sqrt(d)
    M=(1-e)*Z+e*np.maximum(Z,0)
    # In-place fast Walsh transform over the INPUT axis, not a formula for the labels.
    for i in range(d):
        t=M.reshape(len(cols),-1,2,1<<i)
        a,b=t[:,:,0,:].copy(),t[:,:,1,:].copy()
        t[:,:,0,:]=a+b
        t[:,:,1,:]=a-b
    M/=len(ids)
    g=M[cols.index(free[0])]
    assert np.allclose(M,g*par[np.bitwise_and(np.array([query[h] for h in cols])[:,None],ids)],atol=2e-14,rtol=0)
    margin=float(min(abs(g)))
    assert abs(margin-.01/math.sqrt(12)*math.comb(12,6)/4096*20/924/2)<1e-15
    reference=np.hstack((M,-M)); goal=np.tile(ids,2)
    signs=np.repeat([1,-1],len(ids))
    rng=np.random.default_rng(1612)
    trials=0
    for bad in range(-1,len(cols)):
        Y=reference+rng.uniform(-.99*margin,.99*margin,reference.shape)
        if bad>=0: Y[bad]*=-1
        bits=(Y<0).astype(int)
        synd=np.bitwise_xor.reduce(bits*np.array(cols)[:,None],axis=0)
        for j,h in enumerate(cols): bits[j,synd==h]^=1
        c=bits[cols.index(free[0])]
        decoded=sum((bits[cols.index(h)]^c)<<j for j,h in enumerate(free[1:]))
        assert np.array_equal(decoded,goal)
        assert np.array_equal((1-2*c)*np.sign(g[decoded]),signs)
        trials+=len(goal)
    assert 2**17<8192*18 and 2**18>=8192*19
    # At equality a worst-gain signal and its negative can both be moved to zero.
    worst=np.argmin(abs(g))
    assert np.max(abs(M[:,worst]))<=margin+2e-14
    print('decoded',trials,'/ 155648; min gain',margin)
    print('probe negative-coordinate masks in syndrome-column order', [query[h] for h in cols])

def hinge_moments():
    # Exact parity discrepancies have all smaller moments zero.
    from fractions import Fraction as F
    from math import comb, factorial
    for r in range(2,13):
        z=list(range(-r,r+1,2))
        t=[(-1)**(r-i)*comb(r,i) for i in range(r+1)]
        h=[sum(a*max(v-b,0) for a,v in zip(t,z)) for b in z]
        integral=F(0)
        for i,(l,u) in enumerate(zip(z,z[1:])):
            m=F(h[i+1]-h[i],u-l)
            c=h[i]-m*l
            integral+=m*F(u**r-l**r,r)+c*F(u**(r-1)-l**(r-1),r-1)
        moment=sum(a*v**r for a,v in zip(t,z))
        assert moment==r*(r-1)*integral==2**r*factorial(r)
        assert 2*r*r**(r-1)*max(map(abs,h))>=abs(moment)
    print("exact hinge moment identity and lower bound passed for orders 2..12")

if __name__=='__main__':
    rank_test(np.array(list(it.product([-1.,1.],repeat=6))),61,
              [6,16,38,32,33,38,38,38,48,64,64,64,64,64,64,38,64])
    rank_test(np.arange(-2.,3.)[:,None],62,
              [1,1,2,2,3,3,3,4,3,4,5,4,5,5,4,2,2])
    optimal()
    hinge_moments()
    coding()
