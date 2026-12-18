"""After successful lower replay, sharpen the height bound using reachable residuals."""
import numpy as np
from pathlib import Path
import hashlib, zlib, json, sys
from fractions import Fraction
def height(b,K,r):
    base=Path(__file__).resolve().parent/('replicated' if b>20 else 'pair08')
    meta=json.loads((base/(str(b)+'j.json')).read_text())
    raw=zlib.decompress((base/(str(b)+'j.z')).read_bytes())
    assert meta['K']==K and meta['gain']==85000 and hashlib.sha256(raw).hexdigest()==meta['sha256_i32le']
    N=1<<(b-1)
    ix=(np.arange(N,dtype=np.int32)*3+1)%N
    x,y=np.frombuffer(raw,dtype='<i4').reshape(2,N).astype('i8')
    best=(10**18,0)
    assert 2<=r<=K+1
    for d in range(1,r):
        if d>=3:x,y=y,(x+y)[ix]//2-85000
        v=x if d==1 else y
        # |w| <= 2^(r-1-d), odd. Including the positive endpoint only weakens the bound.
        count=min(N,((1<<(r-1-d))+1)//2)
        best=min(best,(int(min(v[:count].min(),v[-count:].min())),d))
    assert best[0]>=0 and K>=24
    # 2^(K+2)-1 > 2^(K+2-10^-6) using ln 2 > 1/2.
    guaranteed=1-Fraction(r*10**6-best[0],(K+2)*10**6-1)
    return dict(b=b,K=K,r=r,minimum=best[0],depth=best[1],guaranteed=str(guaranteed),rate_floor_millionths=int(guaranteed*10**6))
if __name__=='__main__':print(json.dumps(height(*map(int,sys.argv[1:])),indent=2))
