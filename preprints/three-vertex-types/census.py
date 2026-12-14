"""Canonical code of the component of start after omitting one vertex."""

def code(a, start, omit=-1):
    # AHU code, centre found by two longest paths.
    def far(x):
        parent={x:-1}
        queue=[x]
        for v in queue:
            for w in a[v]:
                if w!=omit and w!=parent[v]:
                    parent[w]=v
                    queue.append(w)
        return queue[-1],parent
    u=far(start)[0]
    v,p=far(u)
    mid=[v]
    while mid[-1]!=u:mid.append(p[mid[-1]])
    def walk(x,q):
        return '('+''.join(sorted(walk(y,x) for y in a[x] if y!=q and y!=omit))+')'
    i=len(mid)//2
    if len(mid)%2:return walk(mid[i],-1)
    x,y=mid[i-1:i+1]
    return '['+''.join(sorted((walk(x,y),walk(y,x))))+']'
