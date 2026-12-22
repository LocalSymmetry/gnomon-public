#!/usr/bin/env python3
"""Verify the main mixture comparisons from stored feasible points and prices.
Pass the study directory. Does not import either planner or score routine.
"""
import sys, json, gzip, hashlib
from collections import Counter
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError('Enable assertions.')
sys.dont_write_bytecode = True
root = Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'code'))
from enclose import D, I, iv, phi, mean, point, logprob, span
from scalars import unpack_fixed, Curve


def read(path):
    raw = (root/path).read_bytes()
    return json.loads(gzip.decompress(raw) if path.endswith('.gz') else raw)


report = read('results/chord_score.json')
assert hashlib.sha256((root/'results/chord_score.json').read_bytes()).hexdigest() == 'e2d7a642978e4d3eacc6655f15b8afcd73bfbdea863ce55ff86fd17323489dba'
for name in ('code/enclose.py','code/scalars.py','instrument/mixture.py','data/order_baselines.json.gz',
             'data/order_inputs.json.gz','data/histories.json.gz','data/mass.json.gz'):
    assert hashlib.sha256((root/name).read_bytes()).hexdigest() == report['sources'][name], name
main = report['sets']['main']
states = read('data/order_inputs.json.gz')
baseline = read('data/order_baselines.json.gz')
assert report['scale']==states['scale']==baseline['scale']==D
assert main['stride']==8 and main['n']==len(main['groups'])==64
names = ['near0','near1','far0','far1']
sides = (1,-1,-1,1)*2
one, half = iv(1),iv(Q(1,2))


def exp(v):
    assert abs(v).h<=16*D and 2*D < factorial(21)*8**21
    term, result = one, one+I(-1,1)
    for j in range(1,21):
        term = term*(v/128)/j
        result += term
    for _ in range(7):
        result = result.square()
    return result


def log(v):
    assert 0<v.l<=v.h<=D
    return I(logprob(v.l).l,logprob(v.h).h)


def view(P,Q):
    # Probability of the plus and minus answer in aligned order.
    a,b = log(P),log(Q)
    return P,Q,a-b,-(a+b)/2


def endpoints(name,k,j):
    sl = slice(8*j,8*j+8)
    entries = unpack_fixed(states['sets'][name]['entries'][k][sl])
    table = baseline['sets'][name][k]['values']
    ends = []
    for t in (0,1):
        row = []
        for sign,(a,p),pair in zip(sides,entries,table[str(t)][sl],strict=True):
            x = sign*p.val(t*a)
            F = I(*pair)
            row.append((exp(x/2-F),exp(-x/2-F),x,F))
        ends.append(row)
    return ends


def parts(ref,choice):
    shifts = [(phi(y)-phi(x),G-F,y-x)
              for (_,_,x,F),(_,_,y,G) in zip(ref,choice,strict=True)]
    return [mean(col) for col in zip(*shifts)]


def risk(ref,choice):
    c,f,d = parts(ref,choice)
    return c+abs(d)/2,f+abs(d)/2


def price(ref,ends,record):
    z,r = [iv(Q(record[key])) for key in ('full','oriented')]
    assert 0<=z.l<=z.h<=D and abs(r).h<=D//2
    out, support = [], []
    for a,b,n in zip(*ends,record['weights'],strict=True):
        t = iv(Q(n))
        assert 0<=t.l<=t.h<=D
        out.append(view(*[(one-t)*u+t*v for u,v in zip(a[:2],b[:2])]))
        A,B,x,_ = out[-1]
        # Along this segment, a positive ratio h makes B+h*A constant.
        da,db = b[0]-a[0],b[1]-a[1]
        assert da.sign()*db.sign()==-1
        h = abs(db)/abs(da)
        g = (one-z)*(A/(A+B)-half)+z*((h*A)/(B+h*A)-half)-r
        support.append(point(min((g*(q[2]-x)).l for q in (a,b))))
    c,f,d = parts(ref,out)
    lower = (one-z)*c+z*f-r*d+mean(support)
    upper = max(c.h,f.h)+(abs(d)/2).h
    bounds = I(lower.l,upper)
    m = record['minimum']
    assert max(bounds.l,m['lower']) <= min(bounds.h,m['upper'])
    assert bounds.sign() and bounds.sign()==I(m['lower'],m['upper']).sign()
    return out,bounds


def correct(x,y):
    assert all(row[2].sign() for row in x)
    return sum(row[2].sign()==y for row in x)


counts, hits = Counter(), Counter()
gap = []
margins = []
for i,row in enumerate(main['groups']):
    name,j = names[i//16],i%16
    a,b = states['sets'][name]['pairs'][j]
    assert row['pair']==[a,b] and row['g']==i+1 and a!=b
    truth = 1 if a>b else -1
    last,early = [endpoints(name,k,j) for k in ('000','202')]
    clean = last[0]
    L,l = price(clean,last,row['plans']['last'])
    E,e = price(clean,early,row['plans']['loop'])
    _,back = price(E,last,row['last_vs_loop'])
    T,rel = price(L,early,row['loop_vs_last'])
    delta = e-l
    assert delta.sign() and delta.sign()==I(row['delta_opt']['lower'],row['delta_opt']['upper']).sign()
    direct = risk(L,E)
    selected = max(v.h for v in direct)<0
    assert selected or max(v.l for v in direct)>0
    assert selected==row['selected'] and (rel.h<0)==row['relative']
    assert e.h<0 and l.h<0
    counts[selected,rel.h<0,delta.h<0,back.l>0]+=1
    chosen = E if selected else L
    relative = T if rel.h<0 else L
    gap.append(risk(L,T) if rel.h<0 else (iv(0),iv(0)))
    # The clean aligned-margin average preserves each view's answer mass.
    center = mean([u[2] for u in clean])
    margins.append((truth*center).l)
    assert (phi(center)-mean([phi(u[2]) for u in clean])).h<0
    hits['average'] += 8*(center.sign()==truth)
    for k,candidate in [('clean',clean),('last',L),('loop',E),('selected',chosen),('relative',relative)]:
        hits[k] += correct(candidate,truth)
print('Direct, relative, better clean optimum, last blocked',counts)
print('A/B hits',hits,'least signed group mean',min(margins)/D)
print('Relative versus last worst mean intervals',[mean(col).ends() for col in zip(*gap)])
assert list(sum(n*flags[j] for flags,n in counts.items()) for j in range(4))==[37,43,45,53]
assert min(margins)>0
assert all(main['summary'][k]['correct']==v for k,v in hits.items())
assert hits==dict(clean=297,average=512,last=434,loop=444,selected=440,relative=453)

# Replay only the already contracted bounds on the primary 2 x 512 curves.
doc = read('data/chord.json.gz')
assert doc['scale']==D and doc['cuts']==[0,1,2,16,49150]
assert doc['sources']['data/order_inputs.json.gz']==report['sources']['data/order_inputs.json.gz']
errors = [iv(Q(1,1<<38)+Q(doc['maxL1'],1<<(39+p)))*2 for p in (37,40,40)]
worst = 0
for name in names:
    for k in ('000','202'):
        cuts = doc['sets'][name+'/'+k]['maxima']
        assert len(cuts)==4 and all(len(v)==257 and min(v)>=0 for v in cuts)
        entries = unpack_fixed(states['sets'][name]['entries'][k])
        assert len(entries)==128
        for i,(a,p) in enumerate(entries):
            u = a*span(0,1)
            m,v,b = p.jet2(u)
            assert a.sign() and v.l>0
            terms = []
            for rows in (((0,),(1,)),((1,),(0,)),((0,1),(0,))):
                basis = Curve(p.polynomials[:4]+tuple(tuple(iv(x) for x in r) for r in rows))
                _,df,ddf = basis.jet2(u)
                terms.append((abs(df/v),abs((ddf*v-df*b)/(v*v*v))))
            for row in cuts:
                z = [iv(Q(row[j],1<<39))+e for j,e in zip((i,i+128,256),errors)]
                slope, bend = [sum(c*v for c,v in zip(z,col)) for col in zip(*terms)]
                worst = max(worst,(slope.square()+bend).h)
assert 4*worst<D
print('Maximum relative slope squared plus bend, primary 1024 curves',worst/D)
