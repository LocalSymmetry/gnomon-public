"""Fixed, training-free sensors. Exact integer inputs. See the report for scope."""
from collections import Counter
from math import comb
from itertools import product

def relu(x):
    return max(0,x)

def and2(a,b):
    return relu(a+b-1)

def bind(bit,x):
    """Product on bit in {0,1}, signed x in [-1,1]."""
    assert bit in (0,1) and -1<=x<=1
    return relu(bit-1+x)-relu(bit-1-x)

def word_features(seq):
    """Sequence of token IDs to two integers per observed ID.
    IDs including OOV retain their original locations. Pass raw, unnormalized tokens.
    """
    n=Counter(seq)
    z=Counter()
    for token,weight in zip(seq,(4,2,1)):
        z[token]+=weight
    return {k:(n[k],z[k]) for k in n}

def slots(n,z):
    """Return occupancies in slots 0,1,2 and count in the rest."""
    if n<0 or int(n)!=n or int(z)!=z or not 0<=z<=7: raise ValueError('invalid counts')
    j=[relu(z-i) for i in range(1,7)]
    a=j[2]-j[3]
    b=j[0]-j[1]-j[2]+j[3]+j[4]-j[5]
    c=z+2*sum((-1)**i*t for i,t in enumerate(j,1))
    if a+b+c>n: raise ValueError('negative tail')
    return a,b,c,n-a-b-c

def layout_bits(rows):
    """Map one-based row IDs to 26-character digit strings on the archived models.
    The caller must verify membership in the model and the >=137 score promise.
    """
    def bit(i,j,z):return int(rows[i][j-1]==str(z))
    A=and2(bit(1,5,0),bit(1,6,1))
    B=1-and2(bit(18,7,7),bit(20,4,5))
    r=bit(6,4,7)
    H=bit(8,4,6)+bit(8,8,2)+bit(10,1,0)
    K=bit(7,7,7)+bit(17,2,7)
    return A,B,r,H,K

def layout_sensor(A,B,r,H,K):
    """Return five existing means' features then two bounded extra scalars.
    This sanity check does not recognize the full archive or certify membership.
    """
    if any(x not in (0,1) for x in (A,B,r,H,K)) or A+B+r+2*H+3*K>3:
        raise ValueError('outside the allowed deficit states')
    g=and2(A,1-r)+and2(r,1-B)+and2(H,B)
    u=bind(g,A+B-1)
    v=bind(g,H-A)
    return A,B,r,H,K,u,v

def score_counts(A,B,r,H,K,u,v,total=1):
    """Decode a sum of sensor tuples with given total mass. Order 137 through 140."""
    m1=A+B+r+2*H+3*K
    m2=2*A+r+H+3*K+u+2*v
    m3=A+K+v
    return m3,m2-3*m3,m1-2*m2+3*m3,total-m1+m2-m3

def selftest():
    if not __debug__: raise SystemExit("Run with assertions enabled")
    from layouts import archive
    for z in range(8):
        assert slots(3,z)[:3]==(z//4,z//2%2,z%2)
    target={3:1068,6:524}
    for model in archive():
        bs=model['blocks']
        total=[0]*7
        counts=[0]*4
        for ids in product(*(range(len(b['local_scores'])) for b in bs)):
            score=model['offset']+sum(b['local_scores'][j] for b,j in zip(bs,ids))
            if score<137:continue
            rows={}
            for b,j in zip(bs,ids):
                digits=b['local_layouts'][j]
                for k in range(0,len(digits),26):
                    rows[b['range'][0]+k//26]=digits[k:k+26]
            obs=layout_sensor(*layout_bits(rows))
            assert score_counts(*obs)==tuple(int(score==s) for s in range(137,141))
            counts[score-137]+=1
            total=[a+b for a,b in zip(total,obs)]
        assert sum(counts)==target[model['lag']]
        assert tuple(counts)==score_counts(*total,total=sum(counts))
        print('lag',model['lag'],'aggregate sensors',total,'score counts',counts)
    print('checked six-hinge decoder, eight codes')
if __name__=='__main__':selftest()
