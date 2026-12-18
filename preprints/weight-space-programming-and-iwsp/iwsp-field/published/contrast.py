"""Independent exact controls for the six-sign tests and 18-bit code. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
from math import comb

def rank(rows):
    basis={}
    for row in rows:
        a=list(map(F,row))
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in basis:
                basis[i]=[x/a[i] for x in a]
                break
            a=[x-a[i]*y for x,y in zip(a,basis[i])]
    return len(basis)

def gate_tests():
    V=list(product((-1,1),repeat=6))
    # The exact SiLU span on this cube consists of all even monomials and six linear ones.
    def mono(mask,x):
        return -1 if sum((mask>>i)&1 for i,z in enumerate(x) if z<0)%2 else 1
    base=[[mono(m,x) for x in V] for m in range(64) if m.bit_count()%2==0 or m.bit_count()==1]
    def verify(gs,want):
        observed=rank(base+[[c*g(*x) for x,c in zip(V,row)] for g in gs for row in base])
        U=[x for x in V if x[0]>0 and all(g(*x)==g(*(-u for u in x)) for g in gs)]
        stacked=[list(x)+[g(*x)*u for g in gs for u in x] for x in U]
        predicted=64-len(U)+rank(stacked)
        assert observed==predicted==want,(observed,predicted,want)
        return observed
    a=lambda x,y,z,u,v,w:x+y
    b=lambda x,y,z,u,v,w:x+y+F(1,100)*z
    c=lambda x,y,z,u,v,w:x*y
    d=lambda x,y,z,u,v,w:z*u
    e=lambda *x:c(*x)+d(*x)
    print('ranks:',[verify(gs,n) for gs,n in
        [([],38),([a],53),([b],64),([c],42),([d],42),([e],44),([c,d],46)]])
    T=[(1-x*y)*z*u*v for x,y,z,u,v,w in V]
    assert all(sum(r*t for r,t in zip(row,T))==0 for row in base)
    assert all(a(*x)*t==0 for x,t in zip(V,T))
    for value in [-2,0,2]:
        coefficient=sum((b(*x)*t for x,t in zip(V,T) if x[3]+x[4]==value),F(0))/64
        assert coefficient==(F(1,400) if value else -F(1,200))
    print('weak-gain coefficients verified exactly')

def code_tests():
    Q=[685,1334,0,2503,1,2,4,2552,8,16,32,64,128,256,3584,512,1024,2048]
    H=list(range(1,15))+[16,17,18,28]
    codes=set()
    for target in range(4096):
        for c in [0,1]:
            word=sum((((target&q).bit_count()+c)%2)<<j for j,q in enumerate(Q))
            syndrome=0
            for j,h in enumerate(H):
                if (word>>j)&1:
                    syndrome^=h
            assert syndrome==0
            codes.add(word)
    # Linearity of the binary encoder identifies minimum distance with minimum nonzero weight.
    assert len(codes)==8192 and min(w.bit_count() for w in codes if w)==3
    assert len({word^flip for word in codes for flip in [0]+[1<<j for j in range(18)]})==155648
    # Integer scale of the weak-ReLU correlations is 100 * sqrt(12) * 4096.
    sums=[]
    for k in range(13):
        numerator=0
        for i in range(k+1):
            for j in range(12-k+1):
                z=13-2*(i+j)
                numerator+=(-1)**i*comb(k,i)*comb(12-k,j)*(99*z+max(z,0))
        sums.append(numerator)
    assert min(map(abs,sums))==10
    print('8192 words, distance 3, 155648 distinct radius-one readings')
    print('signed gain numerators:',sums)

if __name__=='__main__':
    gate_tests()
    code_tests()
