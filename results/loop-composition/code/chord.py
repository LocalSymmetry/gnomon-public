"""Recompute the continuous curvature bounds from stored coefficient envelopes.
The checkpoint reduction is an input. Integer interval arithmetic is used throughout.
"""
from enclose import D, ROOT, iv, point, span, sha, read, Q
from scalars import unpack_fixed, Curve, fetch

LM = 1 << 38
CUTS = (0, 1, 2, 16, 49150)
TOKENS = (330, 389)


def verify():
    doc = fetch(ROOT/'data/chord.json.gz')
    assert sha(ROOT/'data/chord.json.gz') == '9d70d2d34a12cf5961161a291adb83861b62d370026d863ed7895008cdfbcffa'
    for path in ('code/enclose.py', 'code/scalars.py', 'data/histories.json.gz', 'data/order_inputs.json.gz'):
        assert sha(ROOT/path) == doc['sources'][path]
    assert read(ROOT/'data/experiment.json')['archive'] == doc['sources']['data/experiment.npz']
    entries = {(name, k): unpack_fixed(e)
               for name, v in fetch(ROOT/'data/order_inputs.json.gz')['sets'].items()
               for k,e in v['entries'].items()}
    for key, branch in fetch(ROOT/'data/histories.json.gz').items():
        s = branch['scalar']
        assert s['scale'] == D and s['row'] == 'shared' and '_'.join(map(str, s['history'])) == key
        entries['fit', key] = unpack_fixed(s['entries'])
    assert len(entries) == 66 and all(len(v) == 128 for v in entries.values())
    assert doc['scale'] == D and tuple(doc['cuts']) == CUTS
    assert len(set(doc['ids']))==16 and not set(TOKENS)&set(doc['ids'])
    assert set(doc['sets'])=={n+'/'+k for n,k in entries}
    for p in [37,40]:
        eps=iv(Q(1,LM)+Q(doc['maxL1'],LM*(1<<(p+1))))
        assert doc['err'][str(p)]==eps.h
    for tag,item in doc['sets'].items():
        assert len(item['maxima'])==len(CUTS)-1
        assert all(len(v)==257 and min(v)>=0 for v in item['maxima'])
        if tag.endswith('/202'):
            assert len(item['replay'])==128 and all(0<=h-l<D//10**6 for l,h in item['replay'])
    return doc,entries



def coordinates(entry):
    _,p=entry
    def make(*rows):
        return Curve(tuple(p.polynomials[:4])+tuple(tuple(iv(s) for s in x) for x in rows))
    # z_v = (N r . head_v) f / den + (N P y . head_v) / den
    #       + (N P u . head_v) s / den, with s = t * read
    return make([0],[1]),make([1],[0]),make([0,1],[0])


def relative(h,w):
    # The actual pulse coefficient is u in [0, read] or [read, 0].
    # h is the terminal margin m(u), and w the signed scalar read.
    assert w.sign()
    u=w*span(0,1)
    _,m1,m2=h.jet2(u)
    assert m1.l>0
    f=[p.jet2(u)for p in coordinates((w,h))]
    v=[x[1]/m1 for x in f]
    a=[(x[2]-z*m2)/m1.square()for x,z in zip(f,v,strict=True)]
    return m1,[abs(z)for z in v],[abs(z)for z in a]

def block(doc,tag,entries):
    cuts=doc['sets'][tag]['maxima']
    eps=[2*point(doc['err'][k])for k in ('37','40','40')]
    upper=lambda r,i:[iv(Q(r[j],2*LM))+e for j,e in zip([i,i+128,256],eps)]
    low=10**50
    slope=bend=-1
    cost=-1
    for i,(w,h)in enumerate(entries):
        v,a,b=relative(h,w)
        low=min(low,v.l)
        for j,row in enumerate(cuts):
            z=upper(row,i)
            s=sum(r*u for r,u in zip(a,z,strict=True))
            c=sum(r*u for r,u in zip(b,z,strict=True))
            penalty=(s.square()+c).h
            slope=max(slope,s.h);bend=max(bend,c.h)
            if penalty>cost:
                cost=penalty
                worst=[i+1,j+1]
    assert cost<D//4 and low>0,(tag,cost/D,worst)
    return dict(n=len(entries),witness=worst,lower_pulse_slope=point(low).json(),
                upper_relative_slope=point(slope).json(),upper_relative_bend=point(bend).json(),
                upper_total=point(cost).json())
def main():
    doc,records=verify()
    out={name+'/'+k:block(doc,name+'/'+k,d)for (name,k),d in records.items()}
    worst=max(out,key=lambda k:out[k]['upper_total']['upper'])
    n=sum(v['n']for v in out.values())
    assert n==8448
    print(n,'strict terminal chord certificates. Largest upper bound',worst,out[worst])
    print('Overall slope bounds',min(v['lower_pulse_slope']['lower']for v in out.values())/D,
          max(v['upper_relative_slope']['upper']for v in out.values())/D)

    expected = read(ROOT/'results/chord.json')
    assert expected['n'] == n and expected['sets'] == out and expected['worst'] == worst
    print("All 66 blocks match the original certificate.")


if __name__ == '__main__':
    main()
