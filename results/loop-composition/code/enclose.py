"""Integer enclosures for one-dimensional paths. Inputs are exact finite numbers.

The floating sigmoid only suggests a Bernoulli parameter. Every accepted
inequality is checked with integer arithmetic, including the logarithms.
"""
from __future__ import annotations
from fractions import Fraction as Q
from math import isqrt, exp
from functools import lru_cache
from pathlib import Path
import hashlib, json
from dataclasses import dataclass
if not __debug__:
    raise RuntimeError("Run without -O. Assertions are checked claims.")
ROOT=Path(__file__).resolve().parents[1]
D=1<<96

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):
    return json.loads(path.read_bytes())
def save(path,d):
    path.write_text(json.dumps(d,indent=2,allow_nan=False)+'\n')
def encode(x):
    n,d=float(x).as_integer_ratio()
    assert D%d==0
    return n*(D//d)
def vec(a):
    return [encode(x) for x in a]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))
def ratio(n,d):
    assert d>0
    return I((D*n)//d,-((-D*n)//d))
def iv(x):
    if type(x) is I:return x
    if type(x) is int:return I(x*D,x*D)
    if type(x) is Q:return ratio(x.numerator,x.denominator)
    raise TypeError(type(x))
def hull(x,y):
    a,b=iv(x),iv(y)
    return I(min(a.l,b.l),max(a.h,b.h))
def span(a,b):
    assert a<=b
    return I(iv(a).l,iv(b).h)
def imax(a,b):
    return I(max(a.l,b.l),max(a.h,b.h))
def point(a):
    return I(a,a)

@dataclass(frozen=True,slots=True)
class I:
    l: int
    h: int
    def __post_init__(self):
        assert type(self.l) is int and type(self.h) is int and self.l<=self.h
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,b):
        if type(b) is int:return I(self.l+b*D,self.h+b*D)
        b=iv(b)
        return I(self.l+b.l,self.h+b.h)
    __radd__=__add__
    def __sub__(self,b):
        b=iv(b)
        return I(self.l-b.h,self.h-b.l)
    def __rsub__(self,b):return iv(b)-self
    def __mul__(self,b):
        if type(b) is int:return I(self.l*b,self.h*b) if b>=0 else I(self.h*b,self.l*b)
        b=iv(b)
        v=(self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h)
        return I(min(v)//D,-((-max(v))//D))
    __rmul__=__mul__
    def __truediv__(self,b):
        if type(b) is int:
            assert b>0
            return I(self.l//b,-((-self.h)//b))
        b=iv(b)
        assert b.l>0
        return self*I(D*D//b.h,-((-D*D)//b.l))
    def square(self):
        a,b=self.l*self.l,self.h*self.h
        return I(0 if self.l<=0<=self.h else min(a,b)//D,-((-max(a,b))//D))
    def sqrt(self):
        assert self.l>0,(self.l,self.h)
        return I(isqrt(self.l*D),isqrt(self.h*D)+1)
    def __abs__(self):
        return I(max(0,self.l,-self.h),max(self.h,-self.l))
    def mid(self):
        return (self.l+self.h)/(2*D)
    def ends(self):
        return [self.l/D,self.h/D]
    def json(self):
        return dict(lower=self.l,upper=self.h,scale=D,approx=self.ends())
    def around(self):
        return I(-max(-self.l,self.h),max(-self.l,self.h))
    def width(self):return self.h-self.l
    def sign(self):
        return 1 if self.l>0 else -1 if self.h<0 else 0

# For u in [1,2], t=(u-1)/(u+1) in [0,1/3]. Bound the
# positive series 2*(t+t^3/3+...) through 65 and its tail.
assert Q(2*D*9,67*8*3**67)<1
def log_mantissa(x):
    assert D<=x<=2*D
    a=(D*(x-D))//(x+D)
    b=a+1
    al,bu=(a*a)//D,(b*b+D-1)//D
    lo,hi=0,0
    for k in range(1,67,2):
        lo+=a//k
        hi+=(b+k-1)//k
        a,b=(a*al)//D,(b*bu+D-1)//D
    return I(2*lo,2*hi+1)
LOG_TWO=log_mantissa(2*D)
def logprob(x):
    assert 0<x<=D
    j=D.bit_length()-x.bit_length()
    return log_mantissa(x<<j)-j*LOG_TWO

@lru_cache(maxsize=65536)
def proposal(p):
    a,b=logprob(p),logprob(D-p)
    return -((a*p+b*(D-p))/D),b-a
def trial(x):
    q=int(D/(1+exp(min(35.,abs(x)/D))))
    if x<0:q=D-q
    q=max(1,min(D-1,q))
    h,m=proposal(q)
    s=point(x)
    d=abs(s-m).h
    return q,h-s*point(q),d

def at_loss(x):
    # ell(s)=log(1+exp(-s)) is convex with curvature <= 1/4.
    # At log((1-p)/p) its tangent is H(p)-p*s.
    q,z,d=trial(x)
    return I(z.l,z.h+(d*d+8*D-1)//(8*D))
def loss(x):
    if x.width()<D//10**14:
        v=(x.l+x.h)//2
        z=at_loss(v)
        return I(z.l-(x.h-v),z.h+(v-x.l))
    return I(at_loss(x.h).l,at_loss(x.l).h)
def at_slope(x):
    q,_,d=trial(x)
    return I(-q-(d+3)//4,-q+(d+3)//4)
def slope(x):
    if x.width()<D//10**14:
        v=(x.l+x.h)//2
        z=at_slope(v)
        return I(z.l-(v-x.l+3)//4,z.h+(x.h-v+3)//4)
    return I(at_slope(x.l).l,at_slope(x.h).h)
HALF=iv(Q(1,2))
def phi(x):
    if x.width()<D//10**14:return loss(x)+x/2
    d=abs(x)
    return I(at_loss(d.l).l+d.l//2,at_loss(d.h).h+(d.h+1)//2)
def phi1(x):return slope(x)+HALF
def phi2(x):return iv(Q(1,4))-phi1(x).square()
def sign(j):return (1,-1,-1,1)[j%4]
def mean(row):return sum(row)/len(row)
def groups(s):
    assert len(s)%4==0
    return [mean([sign(j)*s[i+j] for j in range(4)]) for i in range(0,len(s),4)]

def audit():
    from decimal import Decimal as Z, localcontext
    import random
    with localcontext() as ctx:
        ctx.prec=100
        r=random.Random(75)
        for _ in range(2000):
            x=r.randint(-12*D,12*D)
            y=r.randint(x,15*D)
            m=I(x,y)
            for f,ref in [(loss,lambda v:(1+(-v).exp()).ln()),(slope,lambda v:-1/(1+v.exp())),
                          (phi,lambda v:(1+(-v).exp()).ln()+v/2),(phi2,lambda v:v.exp()/(1+v.exp())**2)]:
                z=f(m)
                for a in [x,y,(x+y)//2, max(x,min(y,0))]:
                    val=ref(Z(a)/D)*D
                    assert z.l<=val<=z.h,(a,val,z)
            assert at_loss(x).width()<2048 and at_slope(x).width()<D//10**14
    print('Integer endpoints checked against 100-place arithmetic on 2000 intervals.')
if __name__=='__main__':audit()
