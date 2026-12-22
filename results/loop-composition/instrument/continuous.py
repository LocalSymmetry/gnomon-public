"""Small-loop convex scheduler. Only the Python standard library is needed.

A column (a,b) is a signed tilt and gain in the two orthonormal terminal
coordinates. Each site costs e per unit of strength. For fixed forecasts
we can check a continuous schedule against an independent global lower
bound. The certificate uses the exact rational values of the float inputs.
It does not assert that the incoming trajectory is linear.
"""
from itertools import combinations, product
from math import hypot, isqrt
from fractions import Fraction as Q

def _data(a,b,e,beta):
    n=len(e)
    assert len(a)==len(b)==n and beta>0 and all(k>=0 for k in e)
    return tuple(zip(a,b,e))

def _candidates(rows,beta):
    """Full vertices, one-dimensional edges and exact two-column targets."""
    n=len(rows)
    for bits in product([0.,1.],repeat=n):
        x=-sum(a*t for (a,_,_),t in zip(rows,bits))
        y=beta-sum(b*t for (_,b,_),t in zip(rows,bits))
        yield bits
        for i,(a,b,e) in enumerate(rows):
            if bits[i]:continue
            def varying(t):
                if 0.<t<1.:yield bits[:i]+(t,)+bits[i+1:]
            if a:yield from varying(x/a)
            if b:yield from varying(y/b)
            r=a*a+b*b
            if r>e*e:
                t=((a*x+b*y)-e*abs(a*y-b*x)/(r-e*e)**.5)/r
                yield from varying(t)
        for i,j in combinations(range(n),2):
            if bits[i] or bits[j]:continue
            a,b,_=rows[i]
            c,d,_=rows[j]
            det=a*d-b*c
            if not det:continue
            u=(x*d-y*c)/det
            v=(a*y-b*x)/det
            if 0.<u<1. and 0.<v<1.:
                s=list(bits);s[i]=u;s[j]=v
                yield tuple(s)

def _prices(rows,beta):
    # Each dual cell has a linear objective. A maximum occurs at a
    # vertex, at an edge endpoint or at a stationary point on the arc.
    yield (0.,0.)
    yield (-1.,0.)
    yield (1.,0.)
    yield (0.,1.)
    for a,b,e in rows:
        if a and abs(e/a)<=1:yield e/a,0.
        r=a*a+b*b
        if not r or r<e*e:continue
        for g in [1,-1]:
            d=g*(r-e*e)**.5
            yield (a*e-b*d)/r,(b*e+a*d)/r
    for (a,b,e),(c,d,f) in combinations(rows,2):
        det=a*d-b*c
        if det:yield (d*e-b*f)/det,(a*f-c*e)/det
    for bits in product([0,1],repeat=len(rows)):
        x=-sum(a*t for (a,_,_),t in zip(rows,bits))
        y=beta-sum(b*t for (_,b,_),t in zip(rows,bits))
        if y>0:yield x/hypot(x,y),y/hypot(x,y)

def _cost(rows,beta,t):
    x=-sum(a*s for (a,_,_),s in zip(rows,t))
    y=beta-sum(b*s for (_,b,_),s in zip(rows,t))
    return sum(e*s for (_,_,e),s in zip(rows,t))+hypot(x,max(0.,y))

def _lower(rows,beta,w):
    x,y=w
    return beta*y-sum(max(0,x*a+y*b-e)for a,b,e in rows)

def _safe(w):
    # Round both coordinates toward zero on a dyadic mesh. Keep a small
    # margin after projecting a putative arc point onto the unit disk.
    x,y=w
    y=max(0.,y)
    d=max(1.,hypot(x,y))*(1.+2.**-48)
    return int(x/d*2**50)*2.**-50,int(y/d*2**50)*2.**-50

def certificate(a,b,e,beta,t,w,precision=100):
    """Return lower and upper bounds as rational numbers."""
    rows=[tuple(map(Q,row)) for row in _data(a,b,e,beta)]
    t=list(map(Q,t))
    w=tuple(map(Q,w))
    assert len(w)==2 and w[1]>=0 and sum(v*v for v in w)<=1
    assert len(t)==len(e) and all(0<=k<=1 for k in t)
    x=-sum(a*s for (a,_,_),s in zip(rows,t))
    y=max(0,Q(beta)-sum(b*s for (_,b,_),s in zip(rows,t)))
    z=x*x+y*y
    r=1<<precision
    q=isqrt((r*r*z.numerator)//z.denominator)
    hi=sum(e*s for (_,_,e),s in zip(rows,t))+Q(q+1,r)
    lo=_lower(rows,Q(beta),w)
    assert 0<=lo<=hi
    return lo,hi

def solve(a,b,e,beta):
    """Find a primal proposal and a dual certificate for a short loop."""
    a,b,e,beta=list(map(float,a)),list(map(float,b)),list(map(float,e)),float(beta)
    rows=_data(a,b,e,beta)
    choose=lambda t:(_cost(rows,beta,t),sum(0.<v<1. for v in t),t)
    t=min(_candidates(rows,beta),key=choose)
    w=max(map(_safe,_prices(rows,beta)),key=lambda k:_lower(rows,beta,k))
    exact=[tuple(map(Q,row))for row in rows]
    if _lower(exact,Q(beta),tuple(map(Q,w)))<0:w=(0.,0.)
    lo,hi=certificate(a,b,e,beta,t,w)
    return dict(strength=t,price=w,lower=float(lo),upper=float(hi),gap=float(hi-lo))

if __name__=='__main__':
    for a in [[.25,.25],[.25,-.25]]:
        for beta in [1.,.6]:
            proposal=solve(a,[.45,.45],[.30,.30],beta)
            print(a,beta,proposal)
            assert proposal['gap']<1.e-12
