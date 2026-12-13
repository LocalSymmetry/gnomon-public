"""Independent bounded certificate for tricyclic graphs with zero, one or two direct leaves.
Python 3.10+. No imported graph data or libraries. Every inequality used is necessary.
All vertices are retained. Different checksum values certify difference, never equality.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement as cwr, permutations, product
import json

def ends(p,e):
    a,b=e
    return tuple(sorted((p[a],p[b])))

def kernels():
    for b in range(1,5):
        perms=list(permutations(range(b)))
        for E in cwr(list(cwr(range(b),2)),b+2):
            if min(sum(e.count(i) for e in E) for i in range(b))<3: continue
            reach={0}
            for _ in range(b):
                for a,c in E:
                    if a in reach or c in reach: reach.update((a,c))
            if len(reach)!=b: continue
            if E==min(tuple(sorted(ends(p,e) for e in E)) for p in perms):
                yield b,E,[p for p in perms if tuple(sorted(ends(p,e) for e in E))==E]

def vectors(E,perms):
    """At most two interior marks. Each mark raises available length by four."""
    m=len(E)
    def generate(i,free):
        if i==m:
            yield tuple(ls)
            return
        a,b=E[i]
        first=3 if a==b else 1
        if i and E[i-1]==E[i]: first=max(2,ls[i-1])
        for k in range(first,5+4*free):
            ls[i]=k
            yield from generate(i+1,free-(k-1)//4)
    ls=[0]*m
    # Equal-end bundles are sorted; map each one as a whole, in sorted order.
    orders=set(tuple(sorted(range(m),key=lambda j:ends(p,E[j]))) for p in perms)
    orders.discard(tuple(range(m)))
    for L in generate(0,2):
        if all(L<=tuple(L[j] for j in o) for o in orders): yield L

def core(b,E,L,perms):
    n=b
    ins=[]
    edges=[]
    for (a,c),k in zip(E,L):
        t=list(range(n,n+k-1))
        ins.append(t)
        n+=len(t)
        edges+=list(zip([a]+t,t+[c]))
    adj=[[] for _ in range(n)]
    for a,c in edges:
        adj[a].append(c)
        adj[c].append(a)
    assert len(edges)==n+2 and all(v not in N and len(N)==len(set(N)) for v,N in enumerate(adj))
    gens=[]
    ident=tuple(range(n))
    for p in perms:
        order=sorted(range(len(E)),key=lambda j:ends(p,E[j]))
        if tuple(L[j] for j in order)!=L: continue
        q=list(ident)
        q[:b]=p
        for dst,src in enumerate(order):
            a,c=E[src]
            for i,j in zip(ins[src],ins[dst][::-1] if p[a]>p[c] else ins[dst]):
                q[i]=j
        if tuple(q)!=ident: gens.append(q)
    for i,(a,c) in enumerate(E):
        if a==c:
            q=list(ident)
            for x,y in zip(ins[i],reversed(ins[i])): q[x]=y
            gens.append(q)
        if i and E[i]==E[i-1] and L[i]==L[i-1]:
            q=list(ident)
            for x,y in zip(ins[i],ins[i-1]): q[x],q[y]=y,x
            gens.append(q)
    for q in gens:
        assert tuple(sorted(q))==ident and all(q[a] in adj[q[c]] for a,c in edges)
    return adj, edges, ins, gens

def orbits(n,gens):
    rep=[None]*n
    for i in range(n):
        if rep[i]!=None: continue
        rep[i]=i
        queue=[i]
        for x in queue:
            for q in gens:
                y=q[x]
                if rep[y]==None:
                    rep[y]=i
                    queue.append(y)
    return rep

def placements(n,L,ins,k):
    long=[t for t in ins if len(t)>=4]
    if not long:
        yield from cwr(range(n),k)
        return
    if len(long)>k: return
    def singles(t):
        return t[max(0,len(t)-4):4]
    if len(long)==2:
        for a,b in product(*map(singles,long)):
            yield (a,b)
        return
    t=long[0]
    if k==1:
        for a in singles(t): yield (a,)
        return
    for a in singles(t):
        for b in range(n):
            if not t[0]<=b<=t[-1]: yield tuple(sorted((a,b)))
    for i,j in cwr(range(len(t)),2):
        if max(i,j-i-1,len(t)-1-j)<=3: yield t[i],t[j]

def reps(candidates,gens):
    if not gens:
        yield from candidates
        return
    visited=set()
    for mark in candidates:
        if mark in visited: continue
        yield mark
        seen=[mark]
        visited.add(mark)
        for s in seen:
            for p in gens:
                t=tuple(sorted(p[v] for v in s))
                if t not in visited:
                    visited.add(t)
                    seen.append(t)

def path_hist(adj,start,end=None):
    hist=[0]*len(adj)
    def visit(x,seen,l):
        if x==end or end==None: hist[l]+=1
        if x==end: return
        for y in adj[x]:
            if not (seen>>y)&1: visit(y,seen|(1<<y),l+1)
    visit(start,1<<start,0)
    return tuple(hist)

def card_invariant(edges,n,marks):
    # Multiset of color multisets on ALL single-edge-deleted cards.
    E=edges+[(v,n+i) for i,v in enumerate(marks)]
    deck=[]
    for i in range(len(E)):
        adj=[[] for _ in range(n+len(marks))]
        for j,(x,y) in enumerate(E):
            if i!=j:
                adj[x].append(y)
                adj[y].append(x)
        col=[len(A) for A in adj]
        for _ in range(2):
            col=[(c,tuple(sorted(col[y] for y in A))) for c,A in zip(col,adj)]
        deck.append(tuple(sorted(col)))
    return tuple(sorted(deck))

def check(b,E,L,ps,counts,leafless,unresolved,ties):
    adj,edges,ins,gens=core(b,E,L,ps)
    n=len(adj)
    rep=orbits(n,gens)
    if max(L)<=2:
        # Otherwise deletion between degree-two vertices forces restoration.
        g=leafless.setdefault(n,[])
        g.append((b,E,L,edges))
    for k in (1,2):
        groups=defaultdict(list)
        for mark in reps(placements(n,L,ins,k),gens):
            if k==1:
                key=len(adj[mark[0]])
            else:
                key=tuple(sorted(rep[v] for v in mark)),mark[0]==mark[1]
            groups[key].append(mark)
        for g in groups.values():
            cnt=counts[k,n+k]
            cnt['placements']+=len(g)
            if len(g)<2: continue
            cnt['coarse_pairs']+=len(g)*(len(g)-1)//2
            by_path=defaultdict(list)
            for mark in g: by_path[path_hist(adj,*mark)].append(mark)
            for hist,tied in by_path.items():
                if len(tied)<2: continue
                cnt['tied_after_paths']+=len(tied)*(len(tied)-1)//2
                ties.append(dict(branches=b,threads=E,lengths=L,marks=tied,paths=hist))
                cards=[card_invariant(edges,n,z) for z in tied]
                if len(set(cards))!=len(tied): unresolved.append((b,E,L,k,tied))

def main():
    counts=defaultdict(Counter)
    leafless={}
    unresolved=[]
    ties=[]
    ker=[]
    for b,E,ps in kernels():
        nk=0
        for L in vectors(E,ps):
            check(b,E,L,ps,counts,leafless,unresolved,ties)
            nk+=1
        ker.append([b,E,nk])
        print('kernel',len(ker),E,nk,'cores, unresolved groups',len(unresolved),flush=True)
    for n,items in sorted(leafless.items()):
        bucket=defaultdict(list)
        for b,E,L,edges in items: bucket[card_invariant(edges,n,())].append((b,E,L))
        for g in bucket.values():
            if len(g)>1: unresolved.append(g)
    out={'kernels':ker,'cores':sum(t[2] for t in ker),
         'leafless':{n:len(t) for n,t in leafless.items()},
         'by_order':{f'{k} leaves, n={n}':dict(c) for (k,n),c in sorted(counts.items()) if c['placements']},
         'totals':{k:dict(sum((c for (l,n),c in counts.items() if l==k),Counter())) for k in (1,2)},
         'path_ties':ties, 'unresolved':unresolved}
    print(json.dumps({k:v for k,v in out.items() if k not in ('kernels','by_order','path_ties')},indent=2)[:1400])
    with open('exact.json','w') as f: json.dump(out,f,indent=2)
    assert len(ker)==15 and not unresolved

if __name__=='__main__': main()

