"""Generate the 20 card-match permutations used in Sharp.lean."""
import networkx as nx
parents=[
    [0,0,0,2,0,4,1,6,1,8],
    [0,0,1,2,3,0,5,6,5,8],
    [0,0,1,2,1,4,0,6,7,0],
    [0,0,1,2,1,0,5,6,0,8]]
def tree(p):
    t=nx.Graph([(i,p[i]) for i in range(1,10)])
    assert nx.is_tree(t)
    return t
def maps(h,g,v):
    a=h.copy()
    a.remove_node(v)
    for w in range(10):
        if g.degree[w]!=h.degree[v]:continue
        b=g.copy()
        b.remove_node(w)
        graph=nx.isomorphism.GraphMatcher(a,b)
        if graph.is_isomorphic():
            order=dict(graph.mapping)
            order[v]=w
            yield [order[x] for x in range(10)]
def fn(row):return '!['+','.join(map(str,row))+']'
def generate():
    h,*gs=map(tree,parents)
    text=''
    for i,p in enumerate(parents):text+=f'def p{i} : V → V := '+fn(p)+'\n'
    for i,g in enumerate(gs,1):
        assert not nx.is_isomorphic(g,h)
        text+=f'\ndef mat{i} : V → V → V := ![\n  '
        rows=[]
        for v in range(10):
            fs=list(maps(h,g,v))
            assert bool(fs)==(h.degree[v]!=i)
            rows.append(fn(fs[0]) if fs else 'id')
        text+=',\n  '.join(rows)+']\n'
    return text
if __name__=='__main__':print(generate())
