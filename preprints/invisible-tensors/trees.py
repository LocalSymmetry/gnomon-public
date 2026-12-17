"""Check the forced leaf deletion on nonisomorphic small trees, independently of arm transfers."""
import networkx as nx
from collections import Counter

def rooted(G,v,parent=-1):
    return tuple(sorted(rooted(G,u,v) for u in G[v] if u!=parent))

def form(G):
    # Minimum of all possible rooted tree codes. Comparing codes needs no labeling.
    return min(rooted(G,v) for v in G)

def forced(G):
    iso=form(G)
    for x in G:
        if G.degree(x)!=1:continue
        w=next(iter(G[x]))
        H=G.copy()
        H.remove_edge(w,x)
        for y in G:
            if y==w or y==x or H.degree(y)!=H.degree(w):continue
            H.add_edge(x,y)
            equal=form(H)==iso
            H.remove_edge(x,y)
            if equal:break
        else:return True
    return False

def screen(G):
    hubs=[x for x in G if G.degree(x)>=3]
    B=nx.Graph()
    B.add_nodes_from(hubs)
    arms={x:[] for x in hubs}
    for x in hubs:
        for y in G[x]:
            prev,u,n=x,y,1
            while G.degree(u)==2:
                prev,u=u,next(v for v in G[u] if v!=prev)
                n+=1
            if u in arms:B.add_edge(x,u)
            else:arms[x].append(n)
    if len(hubs)<3:return 'small'
    if max(dict(B.degree()).values())<=2:return 'path'
    L=max(l for x in hubs if B.degree(x)==1 for l in arms[x])
    for x in hubs:
        if B.degree(x)==1 and L in arms[x]:
            b=next(iter(B[x]))
            c=B.degree(b)
            R=L+nx.shortest_path_length(G,x,b)
            if c==2 or all(R not in arms[z] for z in hubs if B.degree(z)==c-1):
                return 'excluded'
    return 'unscreened'

if __name__=='__main__':
    tally=Counter()
    for n in range(5,15):
        count=Counter()
        for G in nx.nonisomorphic_trees(n):
            hubs=sum(G.degree(v)>=3 for v in G)
            if hubs==0:continue
            mode=screen(G)
            answer=forced(G)
            if mode!='unscreened' and (hubs>=2 or n>7):assert answer,(n,list(G.edges()))
            count[hubs if hubs<3 else mode,answer]+=1
        print(n,'forced,unforced per hub count',[(count[k,True],count[k,False]) for k in (1,2)],flush=True)
        tally.update(count)
    print('total',sum(tally.values()),tally)
