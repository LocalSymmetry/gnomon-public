"""Select cards in the unique-centroid case using only the target tree."""
from census import code

def layout(t):
    a=[list(t[i]) for i in range(len(t))]
    side={(i,j):code(a,i,j) for i,row in enumerate(a) for j in row}
    cards=[tuple(sorted(side[i,j] for i in row)) for j,row in enumerate(a)]
    size=lambda i,j:side[i,j].count('(')
    cents=[j for j,ns in enumerate(a) if all(2*size(i,j)<=len(a) for i in ns)]
    if len(cents)==2:return cards,('bi',[])
    c,=cents
    def rooted(i,j,x=-1):
        return '('+''.join(sorted(rooted(w,i,x) for w in a[i] if w!=j and w!=x))+')'
    def leaves(i,j):
        if len(a[i])==1:yield i
        else:
            for w in a[i]:
                if w!=j:yield from leaves(w,i)
    def pick(i,j):return next(leaves(i,j))
    def deep(v):
        if len(a[v])==1:return v
        y=min((y for y in a[v] if y!=c),key=lambda y:size(y,v))
        return pick(y,v)
    bs=sorted(a[c],key=lambda i:size(i,c))
    u,v=bs[0],bs[-1]
    if 2*size(v,c)==len(t)-1:
        if len(bs)==2:
            if rooted(u,c)!=rooted(v,c):
                if min(len(a[u]),len(a[v]))>=3:
                    return cards,('unequal',[c,pick(u,c),pick(v,c)])
                return cards,('unequal',[c,u,v])
            return cards,('equal',[c,u,deep(u)])
        if size(bs[-2],c)==size(v,c)-1:
            return cards,('tie',[c,v,deep(v)])
        other=[x for w in bs[:-1] for x in leaves(w,c)]
        x=next((x for x in other if rooted(c,v,x)==rooted(v,c)),other[0])
        return cards,('one',[c,pick(v,c),x])
    if size(v,c)>size(u,c)+1:return cards,('wide',[c,deep(u),pick(v,c)])
    return cards,('narrow',[c,deep(u),u])
