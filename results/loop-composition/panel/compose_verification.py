"""Finite prefix composition audit. Run with the study root as sole argument.

Reads only archived scalar histories, mass data and their public dependencies.
Uses the study's integer enclosure and curve primitives. No result files.
"""
import sys
import gzip
import json
import hashlib
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions.')
sys.dont_write_bytecode = True
root = Path(sys.argv[1]).resolve()
def packed(name):
    return json.loads(gzip.decompress((root/'data'/f'{name}.json.gz').read_bytes()))

mass = packed('mass')
assert hashlib.sha256((root/'data/mass.json.gz').read_bytes()).hexdigest() == 'df4305343e17c40d042cad53160872a5f486bda547cff70877703d7a3daf5b9c'
for name in ('code/scalars.py','code/enclose.py','data/histories.json.gz'):
    digest = mass['sources'][name]
    assert hashlib.sha256((root/name).read_bytes()).hexdigest() == digest, name
assert json.loads((root/'data/experiment.json').read_bytes())['archive'] == mass['experiment']
sys.path.insert(0, str(root/'code'))
from enclose import D, I, iv, mean, point, span
from scalars import unpack_fixed

hist = packed('histories')
assert mass['scale'] == D == 1 << 96
G = 32
entries = {}
for key in ('000','100','101'):
    sequence = [128*int(i) for i in key]
    branch = hist['_'.join(map(str, sequence))]
    raw, coefficients = branch['run'], branch['scalar']
    assert raw['history'] == coefficients['history'] == sequence
    assert raw['row'] == coefficients['row'] == 'shared'
    assert raw['archive'] == coefficients['archive'] and coefficients['scale'] == D
    entries[key] = unpack_fixed(coefficients['entries'])
    assert len(entries[key]) == 4*G

def margins(key, s=0):
    return [p.val(a*iv(s)) for a, p in entries[key]]

def full(key, s=0):
    v = mass['history'][key]['values'][str(s)]
    assert len(v) == 4*G
    return [I(*x) for x in v]

def difference(x, y):
    return [u-v for u,v in zip(x,y,strict=True)]

def signed(x, y):
    d = difference(x,y)
    return [(d[i]-d[i+1]-d[i+2]+d[i+3])/4 for i in range(0,len(d),4)]

# Evaluate log(cosh(m/2)) independently. The constant log(2) cancels.
# Bound the tail after cosh term 32 and the alternating log after term 50.
assert 2*D*Q(3,5)**34 < factorial(34)
assert D < 51*4**51

def conditional(m):
    assert 5*abs(m).h <= 6*D
    z = m.square()/4
    term, u = iv(1), I(0,1)
    for k in range(2,33,2):
        term = term*z/(k*(k-1))
        u += term
    assert 0 <= u.l <= u.h <= D//4
    power, value = u, I(-1,1)
    for k in range(1,51):
        value += power/k
        power *= -u
    return value

def common(key, s, m):
    return [mean(list(map(conditional,m))),mean(full(key,s))]

# A conditional label loss has second derivative at least
# (4/25) m'**2 - |m''|, since cosh(0.6) <= 1 + 18/97 < 5/4.
convex = []
for read, p in entries['101']:
    m, dm, d2m = p.jet2(read * span(0,1))
    assert 5*abs(m).h <= 6*D
    convex.append(iv(Q(4,25))*(read*dm).square() - abs(read.square()*d2m))
assert min(z.l for z in convex) > 0
cost = mass['history']['101']['kappa_cost']
assert len(cost) == 4*G and min(cost) >= 0
K = point(sum(cost))/(4*G)
print('Conditional curvature floor', min(z.l for z in convex)/D, 'full deficit cap', K.h/D)

m0, m1, m3 = [margins(h) for h in ['000','100','101']]
c0, c1, c3 = [common(h,0,m) for h,m in zip(['000','100','101'],[m0,m1,m3])]
d1, d3 = signed(m1,m0), signed(m3,m1)
tau = Q(1,400)
assert d1[0].l*400 >= D and d3[0].h*400 <= -D
print('Group 1 first and third', d1[0].ends(), d3[0].ends())
knots = [Q(i,8) for i in range(2,6)]
points = {}
for s in knots:
    m4 = margins('101',s)
    c4 = common('101',s,m4)
    d4, net = signed(m4,m3), signed(m4,m0)
    step = [abs(x)+abs(y)+abs(z) for x,y,z in zip(d1,d3,d4,strict=True)]
    gains = [(u-abs(v))/(2*G) for u,v in zip(step,net,strict=True)]
    assert gains[0].l*400*G >= D
    rough = [v + mean(step)/2 for v in difference(c4,c0)]
    tight = [v + mean(list(map(abs,net)))/2 for v in difference(c4,c0)]
    # Compare the direct expression to literal sums of prefix changes.
    for axis in range(2):
        chain = sum((v[axis]-u[axis]+mean(list(map(abs,d)))/2
                     for u,v,d in [(c0,c1,d1),(c1,c3,d3),(c3,c4,d4)]),iv(0))
        check = chain - rough[axis]
        residual = chain - tight[axis] - sum(gains,iv(0))
        assert check.l <= 0 <= check.h and residual.l <= 0 <= residual.h
    points[s] = rough, gains
    print('Knot',s,'stepwise full',rough[1].ends(),'fixed-key full',tight[1].ends())

def upper(stop, subset=(), bit=False, sharp=False):
    assert not (bit and subset)
    nodes = [s for s in knots if s <= stop]
    def local(s, axis):
        gross, gains = points[s]
        discount = iv(tau/G) if bit else sum((gains[i] for i in subset),iv(0))
        return gross[axis]-discount
    def ceiling(a,b,axis):
        left, right = [local(t,axis).h for t in (a,b)]
        top = max(left, right)
        if sharp and axis:
            # The semiconvex chord's derivative with respect to the
            # interpolation fraction is smallest at the right knot.
            assert right - left >= (K*iv((b-a)**2)/2).h
            return right
        return top + ((K*iv((b-a)**2)/8).h if axis else 0)
    return tuple(max(ceiling(a,b,k) for a,b in zip(nodes,nodes[1:])) for k in range(2))

for stop, expected in zip(knots[1:], (0,1,8)):
    gross, gains = points[stop]
    order = sorted(range(G), key=lambda i: -gains[i].l)
    # One fixed subset must work everywhere. Right-end ranking provides
    # a candidate only. The endpoint obstruction proves band minimality.
    n = next(n for n in range(G+1) if max(upper(stop,order[:n])) < 0)
    assert n == expected
    ids = sorted(i+1 for i in order[:n])
    print('Band through',stop,'groups',ids,'upper',tuple(x/D for x in upper(stop,order[:n])))
    print('Increasing upper chord, full cap',upper(stop,order[:n],sharp=True)[1]/D)
    if n:
        best_credit = sum(sorted((max(0,z.h) for z in gains),reverse=True)[:n-1])
        obstruction = gross[1].l-best_credit
        assert obstruction > 0
        print('Full lower for budget',n-1,'at right end',obstruction/D)

bit = upper(Q(1,2),bit=True)
assert bit[0]*1000000 < -1147*D and bit[1]*10000000 < -18*D
print('One bit through 1/2, upper',tuple(x/D for x in bit),'discount',tau/G)
sharp = upper(Q(1,2), bit=True, sharp=True)
assert sharp[1]*10**10 < -36954*D
print('One bit, increasing upper chord, full cap',sharp[1]/D)
