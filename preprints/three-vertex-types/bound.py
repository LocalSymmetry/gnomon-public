"""Test prescribed sets of at most three unmarked vertex-deletion types."""
from oriented import layout
from collections import Counter,defaultdict
import sys
import networkx as nx

def select(t):
    cards,(kind,pick)=layout(t)
    if kind!='bi':return cards,('uni',pick)
    n=len(t)
    a,b=[v for v,c in enumerate(cards) if max(k.count('(') for k in c)==n//2]
    def children(v,p):return [w for w in t[v] if w!=p]
    def rooted(v,p):
        return '('+''.join(sorted(rooted(w,v) for w in children(v,p)))+')'
    def bysize(v,p):
        return sorted(children(v,p),key=lambda w:len(rooted(w,v)))
    def leaf(v,p):
        return leaf(bysize(v,p)[0],v) if len(t[v])>1 else v
    if rooted(a,b)!=rooted(b,a):
        if min(len(t[a]),len(t[b]))>=3:
            return cards,('unequalFork',[a,leaf(a,b),leaf(b,a)])
        if len(t[a])>len(t[b]):a,b=b,a
        return cards,('unequalStem',[a,b]+([leaf(b,a)] if len(t[b])>=3 else []))
    if len(t[a])>=3:
        order=bysize(a,b)
        choice=[a,order[0],leaf(order[0],a)]
        if len(t[order[0]])==1:choice[-1]=leaf(order[-1],a)
        return cards,('equalFork',choice)
    u,p=a,b
    while len(t[u])==2:p,u=u,children(u,p)[0]
    if len(t[u])==1:
        return cards,('path',nx.shortest_path(t,u,a)[:3])
    def descend(v,p,d):
        if len(t[v])==1:yield (d,v)
        for w in children(v,p):yield from descend(w,v,d+1)
    small=bysize(u,p)[0]
    tips=list(descend(u,p,0))
    x=max(tips if len(tips)==2 else list(descend(small,u,1)))[1]
    # With four central path vertices, moving the leaf to the second one
    # can imitate the fork-neighbour deletion, but destroys the equal split.
    y=a if nx.shortest_path_length(t,a,u)==2 and len(t[next(iter(t[x]))])==3 else p
    return cards,('equalStem',[u,y,x])

def check(n):
    rows=[]
    ix=defaultdict(set)
    for i,t in enumerate(nx.nonisomorphic_trees(n)):
        cards,(kind,pick)=select(t)
        selected={cards[x] for x in pick}
        assert 1<=len(selected)<=3
        for f in set(cards):ix[f].add(i)
        rows.append((kind,selected,sum(d*d for _,d in t.degree())))
    c=Counter()
    for i,(kind,pick,e) in enumerate(rows):
        c[kind]+=1
        c[len(pick)]+=1
        rivals=set.intersection(*(ix[t] for t in pick))-{i}
        for j in sorted(rivals):
            c["fail"]+=1
            c["equalE"]+=int(rows[j][2]==e)
            if c['fail']<=4:print("rival",n,i,j,kind,e,rows[j][2],sorted(pick),flush=True)
    if n<=9:
        forest={}
        for i,t in enumerate(nx.nonisomorphic_trees(n)):
            cards,(kind,pick)=select(t)
            for v in t:
                g=t.copy()
                g.remove_node(v)
                key=cards[v]
                for f,h in forest.items():
                    if len(f)==len(key):assert nx.is_isomorphic(g,h)==(f==key)
                forest[key]=g
    print(n,len(rows),*(c[k] for k in keys),flush=True)
keys='uni unequalFork unequalStem equalFork equalStem path'.split()+[1,2,3,'fail','equalE']
if __name__=='__main__':
    print("n trees",*keys)
    for n in range(3,1+int(sys.argv[1] if len(sys.argv)>1 else 18)):check(n)
