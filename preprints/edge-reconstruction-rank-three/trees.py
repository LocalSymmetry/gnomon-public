"""Independent terminal check for the ten path ties, using the five-edge tree."""
from pathlib import Path
import json

data=json.loads(Path("exact.json").read_text())
assert len(data["path_ties"])==10
for row in data["path_ties"]:
    b=row["branches"]
    n=b
    adj=[set() for _ in range(b+sum(x-1 for x in row["lengths"]))]
    for (a,z),L in zip(row["threads"],row["lengths"]):
        path=[a]+list(range(n,n+L-1))+[z]
        n+=L-1
        for i,j in zip(path,path[1:]):
            adj[i].add(j)
            adj[j].add(i)
    degrees=[]
    for u,v in row['marks']:
        assert u!=v and v not in adj[u]
        common=adj[u]&adj[v]
        assert len(common)==1
        degrees.append(len(adj[next(iter(common))]))
    assert sorted(degrees) in ([2,3],[2,4])
    print('order',n+2,'roots',row['marks'],'common degrees',degrees,'tree counts',[i-2 for i in degrees])
print("All ten pairs distinguished by the tree with arm lengths 2,2,1.")
