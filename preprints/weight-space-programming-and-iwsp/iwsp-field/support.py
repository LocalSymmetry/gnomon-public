"""Small exact tests and fixed measurement matrices. Python >=3.10 and numpy."""
from pathlib import Path
from itertools import combinations, product, permutations
import math, json, sys
import numpy as np
ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'published'))
from contrast import rank
from budget import design, stack

def walsh():
    return np.array([[(-1)**((i&j).bit_count()) for j in range(64)] for i in range(64)],dtype=np.int64)

def six():
    b=json.loads((ROOT/'published'/'bank.json').read_text())
    trusted=b['trusted']
    assert trusted==[i for i in range(64) if i.bit_count()%2==0 or i.bit_count()==1]
    assert len(b['queries'])==26
    w=walsh()
    raw=list(w[trusted])
    # Each column of dec will act on these pooled readings.
    dec={j:np.eye(64,dtype=np.int64)[k] for k,j in enumerate(trusted)}
    fam={}
    for i,q in enumerate(b['queries'],38):
        t=q['terms']
        assert t==fam.setdefault(q['family'],t)
        assert all(j.bit_count()%2==0 for j in t)
        raw.append(w[t].sum(0)*w[1<<(q['sign_index']-1)])
        v=np.eye(64,dtype=np.int64)[i]
        for j in q['subtract']:
            v-=dec[j]
        assert q['recover'] not in dec
        dec[q['recover']]=v
    assert len(fam)==5
    raw=np.stack(raw)
    dec=np.stack([dec[i] for i in range(64)])
    assert np.array_equal(dec@raw,w)
    assert np.array_equal(w.T@w,64*np.eye(64))
    def reach(products):
        return sorted(set(trusted).union(*(set(i^g for i in trusted) for g in products)))
    five=reach([33,46,54,27,29]) # 16,2346,2356,1245,1345
    assert len(five)==62 and len(reach([33,46,54,27,5,60]))==64
    assert len(reach([1]))==64
    return w, trusted, five, raw, dec

def ternary():
    # One bit for a negative difference, the other for a positive one.
    x=list(product((0,1,2),repeat=3))
    idx=[sum(z<<(2*k) for k,z in enumerate(t)) for t in x]
    w,t,_,_,_=six()
    base=w[t][:,idx]
    h=np.array([math.prod(0 if z==0 else 1 if z==2 else -1 for z in e) for e in x])
    u=w[1,idx]*w[4,idx]*w[16,idx] # one trusted sign under an even mask
    assert np.array_equal(base@h,np.zeros(38))
    assert u@h==8
    return idx,base,h,u

def positions():
    x=np.arange(4,dtype=np.int64)
    B=np.array([np.ones_like(x),x])
    G=np.vstack([B,B*(x>=2)])
    inv=np.array([[1,-1,-1,1],[0,1,0,-1],[0,0,3,-1],[0,0,-2,1]])
    assert np.array_equal(inv@G,np.eye(4))
    return B,G,inv

def deck():
    # Classify four possible unlabeled cards on five vertices by degrees.
    parents={
      "C":[(0,1),(1,2),(2,3),(3,0)], "P":[(0,1),(1,2),(2,3),(3,4)],
      "S":[(0,1),(0,2),(0,3),(0,4)], "T":[(0,1),(1,2),(2,0),(3,4)],
      "F":[(0,1),(0,2),(0,3),(3,4)], "W":[(0,1),(1,2),(2,0),(0,3)]}
    types=[(2,2,1,1,0),(3,1,1,1,0),(2,1,1,1,1),(2,2,2,0,0)]
    def deg(es):
        return tuple(sorted((sum(v in a for a in es) for v in range(5)),reverse=True))
    assert {deg(es) for es in combinations(combinations(range(5),2),3)}==set(types)
    def column(es):
        cards=[deg(es[:i]+es[i+1:]) for i in range(4)]
        return [cards.count(d) for d in types]
    def canonical(es):
        return min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in es))
                   for p in permutations(range(5)))
    # Distinct types can have identical degrees. Verify by all relabelings.
    classes={canonical(es):column(es) for es in parents.values()}
    assert len(classes)==6
    labeled=0
    for es in combinations(combinations(range(5),2),4):
        assert classes[canonical(es)]==column(es)
        labeled+=1
    assert labeled==210
    D=np.array(list(map(column,parents.values()))).T
    histogram=np.array([[deg(es).count(i) for i in range(5)] for es in parents.values()]).T
    g=D[1]==1
    trade=np.array([1,-2,0,1,1,-1])
    assert not (D@trade).any() and not (histogram@trade).any()
    assert (D@(g*trade)).any() and len(set(map(tuple,D.T)))==6
    assert rank(D.tolist())==4 and rank(np.vstack((D,D*g)).tolist())==6
    return dict(labeled=labeled,columns=list(parents),D=D.tolist(),mask=g.astype(int).tolist(),
                trade=trade.tolist(),after_mask=(D@(g*trade)).tolist(),
                unrestricted=design(6,D.tolist(),[D.tolist()]))

def jets():
    # U -> X V mod X^2, V -> V. Q=(a+bX)U+(c+dX)V.
    F=np.array([[0,0,1,0],[1,0,0,1]])
    z=np.array([1,0,0,-1])
    keep=F*[1,1,0,0]
    assert not (F@z).any() and (keep@z).any()
    for a,b in product(range(-2,3),repeat=2):
        H=np.array([[a,0],[b,a]])
        M=np.kron(np.eye(2,dtype=int),H)
        assert np.array_equal(F@M,H@F)
    assert rank(np.vstack((F,keep)).tolist())==3
    assert design(4,F.tolist(),[F.tolist()])['nullity']==1
    return dict(start_rank=2,free_rank=3,scalar_rank=2)

def main():
    w,t,f,raw,dec=six()
    idx,base,h,u=ternary()
    assert rank(base.tolist())==26 and rank(np.vstack([base,u]).tolist())==27
    B,G,inv=positions()
    a=design(4,B.tolist(),[B.tolist()])
    assert a['nullity']==0
    assert rank(stack(4,B.tolist(),[B.tolist()],[12]))==4
    out=dict(six=dict(base=len(t),five_pure=len(f),missed=sorted(set(range(64))-set(f)),
                      five_mixed=len(dec),extra=len(dec)-len(t),six_pure=64,one_odd=64),
             ternary=dict(codes=idx,base=26,kernel=h.tolist(),extra=1,rank=27),
             position=dict(calculator=a,used_mask=12),erc=deck(),jets=jets())
    print(json.dumps(out,ensure_ascii=False,indent=2))
    return out
if __name__=="__main__":
    if not __debug__: raise SystemExit("Run with assertions enabled")
    main()
