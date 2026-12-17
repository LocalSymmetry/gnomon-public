"""Finite controls for the coupled-factor and graph steps. Python 3, integer arithmetic."""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from math import comb


def shadows(measure):
    sums=Counter()
    for w,c in measure.items():
        for i in w:sums[w-{i}]+=c
    assert sums and all(x==0 for x in sums.values())
    return len(sums)


def coupled(a,b,k):
    """Two nontrivial blocks with k extra independent bits."""
    def labels(a):
        return [(frozenset(x), x[0] if a==1 else (x[0]^x[1])-1)
                for x in combinations(range(a+2),a)]
    l=a+2
    start=a+b+4
    n=start+2*k
    f={}
    for (x,i),(y,j),word in product(labels(a),labels(b),product(range(2),repeat=k)):
        if i==j:continue
        w=x|{z+l for z in y}|{start+2*u+c for u,c in enumerate(word)}
        f[w]=(1 if (j-i)%3==1 else -1)*(-1)**sum(word)
    assert len(f)==3*2**(a+b+k-1)
    assert shadows(f)
    pairs={(i,j) for i,j in combinations(range(n),2) if all((i in w)!=(j in w) for w in f)}
    assert pairs=={(start+2*u,start+2*u+1) for u in range(k)}
    # All local permutations inducing the same label permutation on the two sides.
    def perms(a):
        z=dict(labels(a))
        out=defaultdict(list)
        for pi in permutations(range(a+2)):
            d={y:z[frozenset(pi[x] for x in w)] for w,y in z.items()}
            assert all(d[y]==z[frozenset(pi[x] for x in w)] for w,y in z.items())
            out[tuple(d[j] for j in range(3))].append(pi)
        return out
    A,B=perms(a),perms(b)
    gens=[]
    for s in ((0,1,2),(1,2,0),(1,0,2)):
        odd=s==(1,0,2)
        if odd and not k:continue
        right=tuple(l+v for v in B[s][0])
        left=A[s][0]
        tail=tuple(i^1 if odd and i<2 else i for i in range(2*k))
        end=tuple(start+v for v in tail)
        gens.append(left+right+end)
        if s==(0,1,2):
            gens.extend(perm+right+end for perm in A[s])
            gens.extend(left+tuple(l+v for v in perm)+end for perm in B[s])
    for u in range(1,k):
        gens.append(tuple(range(start))+tuple(start+(i^1 if i//2 in (0,u) else i) for i in range(2*k)))
    for pi in gens:
        assert sorted(pi)==list(range(n))
        assert all(f[frozenset(pi[i] for i in w)]==c for w,c in f.items())
    for sign in (-1,1):
        seed=next(w for w in f if f[w]==sign)
        queue,seen=[seed],{seed}
        for w in queue:
            for pi in gens:
                u=frozenset(pi[i] for i in w)
                if u not in seen:queue.append(u);seen.add(u)
        assert len(seen)==len(f)//2
    return len(f)


def path():
    f={}
    for p in permutations(range(4)):
        s=(-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
        w=frozenset(tuple(sorted(e)) for e in zip(p,p[1:]))
        assert f.setdefault(w,s)==s
    assert len(f)==12
    assert shadows(f)==15
    degrees=[tuple(sum(i in e for e in w) for i in range(4)) for w in f]
    assert all(len({d[i]-d[j] for d in degrees})>1 for i,j in combinations(range(4),2))
    print('path parity states',len(f),'shadows',shadows(f))


def solve_regular(a,p):
    """Find all possible regular covers containing a prescribed cube.
    Enumerate all matchings meeting it in half. Enforce pairwise intersections,
    equal point counts, equal position frequencies, and absence of global pairs.
    """
    def matchings(U):
        if not U:yield ();return
        i,*r=U
        for j in r:
            for z in matchings([x for x in r if x!=j]):yield ((i,j),)+z
    def cube(M):return frozenset(sum(1<<i for i in row) for row in product(*M))
    first=cube(tuple((2*i,2*i+1) for i in range(a)))
    N=2**a
    neighbors=[]
    for U in combinations(range(p),2*a):
        for M in matchings(U):
            c=cube(M)
            if len(c&first)*2==N:neighbors.append(c)
    good=0
    def walk(fam,rest):
        nonlocal good
        d=len(fam)
        if d>=3 and not (d&(d+1)):
            points=Counter(x for c in fam for x in c)
            if (all(2*z==d+1 for z in points.values())
                    and len({sum(x>>i&1 for x in points) for i in range(p)})==1
                    and not any(all(((x>>i)^(x>>j))&1 for x in points) for i,j in combinations(range(p),2))):
                good+=1
        for i,c in enumerate(rest):
            walk(fam+[c],[z for z in rest[i+1:] if len(c&z)*2==N])
    walk([first],neighbors)
    assert bool(good)==((a,p) in [(1,3),(2,4)])
    return len(neighbors),good


def four_edge():
    """Rank over a prime for all same-histogram 4-edge graphs with no isolates.
    MS-ordered sparse elimination. No rank assumption about distinct isomorphic copies.
    """
    p=1000003
    for n in range(4,9):
        E=list(combinations(range(n),2))
        groups=defaultdict(list)
        for H in combinations(range(len(E)),4):
            deg=Counter(v for i in H for v in E[i])
            if len(deg)==n:groups[tuple(sorted(deg.values()))].append(H)
        for hist,G in groups.items():
            B={}
            for H in G:
                row={r:1 for r in combinations(H,3)}
                while row:
                    lead=max(row)
                    if lead not in B:
                        inv=pow(row[lead],-1,p)
                        B[lead]={u:a*inv%p for u,a in row.items()}
                        break
                    w=row[lead]
                    for u,a in B[lead].items():
                        t=(row.get(u,0)-w*a)%p
                        if t:row[u]=t
                        else:row.pop(u,None)
            print('4 edges',hist,'columns',len(G),'rank mod',p,len(B))


if __name__=='__main__':
    print('signed examples')
    for a,b in ((1,1),(1,2),(2,2)):
        print((a,b),'state counts with 0 to 5 additional binary factors',[coupled(a,b,k) for k in range(6)])
    path()
    print('a, p, half intersections, allowed covers through first cube')
    for a in range(1,6):
        for p in (2*a,2*a+1,2*a+2):
            print(a,p,*solve_regular(a,p))
    four_edge()
