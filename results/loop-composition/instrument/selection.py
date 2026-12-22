"""Lazy selection from a finite set of arrivals. No model dependencies.

The caller supplies valid lower bounds and feasible upper costs in the same
units. Use exact numbers or outward-rounded endpoints, including roundoff in
the bounds. The search never treats a tie as a strict win.
"""
from dataclasses import dataclass

@dataclass(frozen=True)
class Decision:
    route:int
    proven:bool
    tried:tuple
    undecided:tuple
    upper:object
    floors:tuple

def rounds(clean):
    """Yield the next index. Send back (lower, feasible_upper, extra_floors).

    extra_floors[j] bounds route j from below using one more common plane,
    or the third item may be None. The order uses the initial bounds alone.
    Return Decision on success or exhaustion.
    """
    clean=tuple(clean)
    if not clean:raise ValueError('At least one route is required.')
    if not all(x==x for x in clean):raise ValueError('NaN in lower costs.')
    book={}
    for j in sorted(range(len(clean)),key=lambda k:(clean[k],k)):
        lo,hi,extra=yield j
        if not (lo<=hi and clean[j]<=hi):raise ValueError('Contradictory price.')
        extra=clean if extra is None else tuple(extra)
        if len(extra)!=len(clean) or not all(t==t for t in extra):
            raise ValueError('One valid lower price per route is required.')
        book[j]=lo,hi,extra
        leader=min(book,key=lambda k:(book[k][1],k))
        _,upper,plane=book[leader]
        for a in book:
            if any(b[a]>book[a][1] for _,_,b in book.values()):
                raise ValueError('A shared lower bound exceeds a feasible cost.')
        floors=tuple(book[k][0]if k in book else max(clean[k],plane[k])for k in range(len(clean)))
        pending=tuple(k for k,x in enumerate(floors)if k!=leader and x<=upper)
        if not pending:break
    return Decision(leader,not pending,tuple(book),pending,upper,floors)

def choose(clean,price):
    """Return the selection. Only call price(route_index) as needed."""
    it=rounds(clean)
    k=next(it)
    while True:
        packet=price(k)
        try:k=it.send(packet)
        except StopIteration as done:return done.value

if __name__=='__main__':
    table=[(7,8,[7,3,6]),(4,5,[6,4,8]),(8,9,[6,2,8])]
    out=choose([1,2,4],lambda i:table[i])
    assert out.route==1 and out.proven and out.tried==(0,1)
    assert not choose([0,0],lambda i:(2,3,None)).proven
    assert not choose([0,0],lambda i:(2,2,None)).proven
    print('Search, changed incumbent and overlapping prices passed.')
