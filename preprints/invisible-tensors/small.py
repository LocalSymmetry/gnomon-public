"""Admissible graph enumeration and a second, smaller direct rank control.
Run blocks.py for the complete run, including the large groups of columns.
Only columns passing the minimum-star lemma are needed. No symmetry assumption."""
from itertools import combinations
from collections import defaultdict,Counter
import math
P=1000003
assert all(P%i for i in range(2,math.isqrt(P)+1))

def types(n,m):
    E=list(combinations(range(n),2))
    # Order the bits by edge. Only positions of the unions will ever be needed.
    hit=[(1<<i)|(1<<j) for i,j in E]
    full=(1<<n)-1
    groups=defaultdict(list)
    for W in combinations(range(len(E)),m):
        z=0
        for i in W:z|=hit[i]
        if z!=full:continue
        D=[0]*n
        for i in W:
            a,b=E[i];D[a]+=1;D[b]+=1
        d=min(D)
        B=D.copy()
        for i in W:
            a,b=E[i]
            if D[a]==d:B[b]-=1
            if D[b]==d:B[a]-=1
        if min(B)<d:continue
        groups[tuple(sorted(D))].append(sum(1<<i for i in W))
    return groups,E

def rows(G):
    from collections import defaultdict
    A=defaultdict(list)
    for i,x in enumerate(G):
        while x:
            b=x&-x
            A[G[i]^b].append(i)
            x^=b
    return sorted(A.values(),key=len)

def eliminate(G):
    # Relations x_i = sign * x_j. Use them before arithmetic elimination.
    T=rows(G)
    n=len(G)
    parent=list(range(n+1))
    sg=[1]*(n+1)
    def find(i):
        a=i;s=1
        while parent[a]!=a:s*=sg[a];a=parent[a]
        parent[i]=a;sg[i]=s
        return a,s
    def merge(i,j,t):
        a,u=find(i);b,v=find(j)
        if a==b:
            if a!=n and u!=v*t:parent[a]=n;return True
            return False
        if a>b:a,b=b,a
        parent[a]=b;sg[a]=u*v*t
        return True
    dirty=True
    while dirty:
        dirty=False
        for R in T:
            U=Counter()
            for i in R:
                a,s=find(i)
                if a!=n:U[a]+=s
            U=[(a,z) for a,z in U.items() if z]
            if len(U)==1:dirty |= merge(U[0][0],n,1)
            if len(U)==2 and abs(U[0][1])==abs(U[1][1]):
                (a,u),(b,v)=U
                dirty |=merge(a,b,-u//v)
    free={find(i)[0] for i in range(n)}-{n}
    B={}
    for R in T:
        v=Counter()
        for i in R:
            a,s=find(i)
            if a!=n:v[a]+=s
        v={a:z%P for a,z in v.items() if z%P}
        while v:
            a=max(v)
            if a not in B:
                t=pow(v[a],-1,P)
                B[a]={x:c*t%P for x,c in v.items()}
                break
            mult=v[a]
            for x,c in B[a].items():
                r=(v.get(x,0)-mult*c)%P
                if r:v[x]=r
                else:v.pop(x,None)
    return len(free),len(free)-len(B),sum(find(i)[0]!=n for i in range(n))

if __name__=='__main__':
    for m in range(4,7):
        for n in range(4,4*m//3+1):
            groups,E=types(n,m)
            for D,G in sorted(groups.items()):
                if len(G)>4000:
                    print('see blocks.py for',D,len(G))
                    continue
                h,d,s=eliminate(G)
                print('m',m,'n',n,'deg',''.join(map(str,D)),'columns',len(G),'after_identification',h,'surviving_states',s,'nullity_mod_p',d,flush=True)
