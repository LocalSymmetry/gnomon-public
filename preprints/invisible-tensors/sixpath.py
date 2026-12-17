"""Test the rotation-by-two obstruction for the P6 + P4 orbit problem."""
from itertools import permutations,product
from collections import Counter
from fractions import Fraction

def get(A,x,y):
    return A[x][y]

def order(A,w):
    return sum(A[x][y] for i,x in enumerate(w) for y in w[i+1:])
def rotation(A,w):
    return all(A[w[i]][w[j]]==A[w[i-2]][w[j-2]] for i in range(6) for j in range(6))

if __name__=='__main__':
    counts=Counter()
    for a,b,c,d,e in product(range(-2,3),repeat=5):
        if c+d+e:continue
        M=[[0]*6 for _ in range(6)]
        for i in (0,2,4):
            for j,x in [(2,a),(1,c),(3,d),(5,e)]:
                M[i][(i+j)%6]=x
                M[(i+j)%6][i]=-x
            M[i+1][(i+3)%6]=b
            M[(i+3)%6][i+1]=-b
        w=tuple(range(6))
        assert rotation(M,w)
        assert all(sum(z)==0 for z in M)
        counts['row sums and first rotation']+=1
        if order(M,w)!=2:continue
        counts['normalized first order']+=1
        vals={x:order(M,x) for x in permutations(w)}
        if not set(vals.values())<={0,-2,2}:continue
        counts['uniform signs']+=1
        if not all(rotation(M,x) for x in vals if vals[x]):continue
        counts['all rotations']+=1
        print(M)
    print(counts)
    assert counts['all rotations']==0
