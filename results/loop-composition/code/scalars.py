"""Reduce the last two RMS normalizations to six scalar polynomials."""
from enclose import (D, Q, I, iv, ratio, vec, dot, sha, read, save, ROOT)
from dataclasses import dataclass
import json,gzip
from pathlib import Path

def mul(a,b):return [x*y for x,y in zip(a,b,strict=True)]

def conv(x,y):
    a=[0]*(len(x)+len(y)-1)
    for i,u in enumerate(x):
        for j,v in enumerate(y):
            a[i+j]+=dot(u,v)
    return a

def square(x):
    a=[0]*(2*len(x)-1)
    for i,u in enumerate(x):
        a[2*i]+=dot(u,u)
        for j in range(i):
            a[i+j]+=2*dot(u,x[j])
    return a

EPS=iv(Q(1,10**6))

class Head:
    def __init__(self,files):
        self.p=vec(files['post'])
        self.h=mul(vec(files['norm']),[a-b for a,b in zip(*map(vec,files['head_rows']),strict=True)])
        self.u=vec(files['u'])
        self.n=len(self.u)
        assert self.n==len(self.p)==len(self.h)==2048

    def reduce(self,r,y,dr=D,dy=D):
        # The two inputs are vector polynomials in ascending order, encoded
        # as integer vectors over dr,dy. All dot products are exact.
        n=self.n
        assert all(len(z)==n for z in r+y)
        p=[mul(self.p,z) for z in y]
        dp=dy*D
        E=[ratio(z,n*dy*dy) for z in square(y)]
        E[0]+=EPS
        B=[ratio(z,n*dp*dp) for z in square(p)]
        R=[ratio(z,n*dr*dr) for z in square(r)]
        R[0]+=EPS
        T=[ratio(2*z,n*dr*dp) for z in conv(r,p)]
        L=[ratio(dot(self.h,z),D*D*dp) for z in p]
        F=[ratio(dot(self.h,z),D*D*dr) for z in r]
        return Curve(tuple(tuple(z) for z in (E,B,R,T,L,F)))

    def fixed(self,r,y):
        # s is the actual scalar applied to u, before multiplication by the read.
        return self.reduce([vec(r)],[vec(y),self.u])

    def record(self,r,y,x,v):
        return ratio(dot(vec(x),v),D*D),self.fixed(r,y)

def value(row,t):
    s=row[-1]
    for i in range(len(row)-2,-1,-1):s=row[i]+t*s
    return s

def value_grad(row,t):
    s=row[-1]
    d=iv(0)
    for i in range(len(row)-2,-1,-1):
        d=s+t*d
        s=row[i]+t*s
    return s,d

@dataclass(frozen=True,slots=True)
class Curve:
    polynomials: tuple
    def val(self,t):
        E,B,R,T,L,F=(value(a,t) for a in self.polynomials)
        f=E.sqrt()
        return (L+F*f)/(B+T*f+R*E).sqrt()
    def jet(self,t):
        (e,ep),(b,bp),(r,rp),(c,cp),(l,lp),(g,gp)=(value_grad(a,t) for a in self.polynomials)
        f=e.sqrt()
        fp=ep/(2*f)
        n=l+g*f
        np=lp+gp*f+g*fp
        d=b+c*f+r*e
        dp=bp+cp*f+c*fp+rp*e+r*ep
        root=d.sqrt()
        return n/root,(np-n*dp/(2*d))/root
    def jet2(self,t):
        def jet3(row):
            s=row[-1]
            d=z=iv(0)
            for i in range(len(row)-2,-1,-1):
                z=2*d+t*z
                d=s+t*d
                s=row[i]+t*s
            return s,d,z
        (e,ep,e2),(b,bp,b2),(r,rp,r2),(c,cp,c2),(l,lp,l2),(g,gp,g2)=(jet3(a) for a in self.polynomials)
        f=e.sqrt()
        fp=ep/(2*f)
        f2=(e2/2-fp.square())/f
        n=l+g*f
        np=lp+gp*f+g*fp
        n2=l2+g2*f+2*gp*fp+g*f2
        d=b+c*f+r*e
        dp=bp+cp*f+c*fp+rp*e+r*ep
        d2=b2+c2*f+2*cp*fp+c*f2+r2*e+2*rp*ep+r*e2
        root=d.sqrt()
        return (n/root,(np-n*dp/(2*d))/root,
                (n2-(np*dp+n*d2/2)/d+3*n*dp.square()/(4*d.square()))/root)
    def pack(self):
        return [[[a.l,a.h] for a in row] for row in self.polynomials]
    @staticmethod
    def unpack(p):
        return Curve(tuple(tuple(I(*q) for q in row) for row in p))

def fixed_jet(entry,t):
    a,p=entry
    m,z=p.jet(t*a)
    return m,z*a

def pack_fixed(entries):
    return [[[a.l,a.h],p.pack()] for a,p in entries]
def unpack_fixed(entries):
    return [(I(*a),Curve.unpack(p)) for a,p in entries]
def store(path,contents):
    path.write_bytes(gzip.compress(json.dumps(contents,separators=(',',':'),allow_nan=False).encode(),compresslevel=6,mtime=0))
def fetch(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def export(source,folder,arm):
    import numpy as np
    data=ROOT/'data'
    params=data/'experiment.npz'
    assert sha(params)==read(data/'experiment.json')['archive']
    with np.load(params,allow_pickle=False) as f:
        head=Head(f)
        row=vec(f[arm])
    folder.mkdir(exist_ok=True,parents=True)
    for m in sorted(source.glob('*_*_*.json')):
        meta=read(m)
        assert meta['context']['data/experiment.npz']==sha(params)
        tag=m.stem
        assert tag=='_'.join(map(str,meta['history']))
        assert meta['row']==arm and sha(m.with_suffix('.npz'))==meta['archive']
        with np.load(m.with_suffix('.npz'),allow_pickle=False) as f:
            entries=[head.record(r,y,x,row) for r,y,x in zip(f['r'],f['y'],f['x'],strict=True)]
        err=0
        for s,q in meta['readings'].items():
            a=iv(Q(int(s),128))
            maxerr=max(abs(v-p.val(a*b).mid()) for v,(b,p) in zip(q['m'],entries,strict=True))
            err=max(err,maxerr)
        assert err<0.0001,err
        print(tag,'max recorded margin difference',err,flush=True)
        store(folder/(tag+'.json.gz'),dict(archive=meta['archive'],row=arm,history=meta['history'],
              source=sha(m),scale=D,entries=pack_fixed(entries),err=err))

def combine(source,folder,name):
    # Retain observed outcomes alongside the sufficient scalar coefficients.
    doc=read(source/'runs.json')
    keys={}
    for h,rec in doc.items():
        src=source/(h+'.json')
        st=fetch(folder/(h+'.json.gz'))
        assert read(src)==rec and sha(src)==st['source'] and rec['archive']==st['archive']
        assert st['scale']==D and rec['history']==st['history'] and st['row']==rec['row']
        keys[h]=dict(scalar=st,run=rec)
    store(ROOT/'data'/(name+'.json.gz'),keys)
    print('Packed',len(keys),'recorded histories into',name)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('source',type=Path)
    p.add_argument('folder',type=Path)
    p.add_argument('--arm',default='shared')
    p.add_argument('--combine',default='')
    a=p.parse_args()
    if a.combine:combine(a.source,a.folder,a.combine)
    else:export(a.source,a.folder,a.arm)
