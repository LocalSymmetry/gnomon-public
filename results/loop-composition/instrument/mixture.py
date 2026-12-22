"""A two-endpoint output rule for a group with one unknown answer orientation.

Each (A,B) pair holds actual next-token probabilities, before conditioning
on the two options. Use mix_weights on [4] or [8] measurements per group.
All arithmetic here is a float proposal. Code in the study checks intervals.
"""
import math
from dataclasses import dataclass

def logit(p):
    return math.log(p)-math.log1p(-p)

def _p(row):
    a,b=row
    if not (a>0 and b>0 and a+b<=1+1.e-12):
        raise ValueError('Both next-token probabilities must be positive and sum to at most one.')
    return a,b

def _clip(x,a=0.,b=1.):return min(b,max(a,x))
def _phi(x):return abs(x)/2+math.log1p(math.exp(-abs(x)))

def weight(p0,p1,m):
    """Physical weight on p1 to realize log odds m. Clip to the range."""
    a,b=_p(p0);c,d=_p(p1)
    if (c-a)*(d-b)>=0:raise ValueError('Require opposite A and B movements.')
    t=math.exp(-abs(m))
    # Numerator vanishes at p0. Divide by the total change.
    x,y=((a*t-b),(c*t-d))if m>=0 else ((a-t*b),(c-t*d))
    return _clip(x/(x-y))
def mix(p0,p1,t):
    """Mix *probabilities*. Works on full distributions or their A,B entries."""
    if not 0<=t<=1:raise ValueError('Use a probability in the closed unit interval.')
    return tuple((1-t)*a+t*b for a,b in zip(p0,p1,strict=True))

@dataclass(frozen=True)
class Plan:
    weights: tuple
    margins: tuple
    conditional: float
    full: float
    full_price: float
    orientation_price: float

def mix_weights(reference,off,on,align=None):
    """Minimize the worst change of either mean loss for the two possible keys.

    Requires two frozen endpoint distributions on every presentation. All
    views have equal weight. Default alignment repeats (+,-,-,+). For a
    single output, mix the two complete probability vectors using its weight.
    """
    n=len(reference)
    if align is None:
        if n%4:raise ValueError('Specify signs for a group other than four-view blocks.')
        align=(1,-1,-1,1)*(n//4)
    if not n or not len(off)==len(on)==len(align)==n or any(s not in (-1,1)for s in align):
        raise ValueError('Match the three sets of views and one orientation sign per view.')
    boxes=[];target=0.;common=0.;other=0.
    for p,u,v,s in zip(reference,off,on,align,strict=True):
        A,B=_p(p);a,b=_p(u);c,d=_p(v)
        if (c-a)*(d-b)>=0:raise ValueError('A must rise when B falls on the segment.')
        x=math.log(A)-math.log(B)
        target+=s*x
        common+=_phi(x)
        other-=.5*(math.log(A)+math.log(B))
        left,right=sorted((s*math.log(a/b),s*math.log(c/d)))
        # 1 = alpha*pB + beta*pA along the chord.
        # In aligned margin x, full slope = sigmoid(x+shift)-1/2.
        ratio=(b-d)/(c-a)
        shift=s*math.log(ratio)
        boxes.append((left,right,math.exp(shift)))
    L=sum(t[0]for t in boxes);U=sum(t[1]for t in boxes)
    S=_clip(target,L,U)
    def solve(z):
        def response(r):
            if r<=0:return [t[0]for t in boxes]
            if r>=1:return [t[1]for t in boxes]
            ans=[]
            for l,h,c in boxes:
                # y=exp(x). Invert a weighted average of two sigmoids.
                A=(1-r)*c
                B=1-z+z*c-r*(1+c)
                v=math.sqrt(B*B+4*A*r)
                y=2*r/(v+B) if B>=0 else (v-B)/(2*A)
                ans.append(_clip(math.log(y),l,h))
            return ans
        if S==L:r=0.
        elif S==U:r=1.
        else:
            a,b=0.,1.
            for _ in range(52):
                r=(a+b)/2
                if sum(response(r))<S:a=r
                else:b=r
            r=(a+b)/2
        vals=response(r)
        margins=tuple(s*v for s,v in zip(align,vals,strict=True))
        w=tuple(weight(a,b,v)for a,b,v in zip(off,on,margins,strict=True))
        f=-.5*sum(math.log(a)+math.log(b)for a,b in
           (mix(x,y,q)for x,y,q in zip(off,on,w,strict=True)))
        charge=abs(sum(vals)-target)/2
        return Plan(w,margins,(sum(map(_phi,margins))-common+charge)/n,
                    (f-other+charge)/n,z,r-.5)
    lo=solve(0.)
    if lo.full<=lo.conditional:return lo
    hi=solve(1.)
    if hi.full>=hi.conditional:return hi
    for _ in range(42):
        x=solve((lo.full_price+hi.full_price)/2)
        if x.full>x.conditional:lo=x
        else:hi=x
    return x

if __name__=='__main__':
    p0=[(.2,.5),(.2,.5),(.55,.15),(.51,.19)]
    p1=[(.51,.19),(.51,.19),(.15,.55),(.15,.55)]
    solution=mix_weights(p0,p0,p1)
    assert max(solution.conditional,solution.full)<0
    for a,b,u,v in zip(p0,p1,solution.weights,solution.margins,strict=True):
        A,B=mix(a,b,u)
        assert abs(math.log(A/B)-v)<1.e-12
    # The same target with opposite endpoint indexing gives complementary weights.
    alt=mix_weights(p0,p1,p0)
    assert max(abs(u+v-1)for u,v in zip(solution.weights,alt.weights))<1.e-11
    print('Full-head mixing weights',solution.weights)
    print('Worst conditional and full changes',solution.conditional,solution.full)
