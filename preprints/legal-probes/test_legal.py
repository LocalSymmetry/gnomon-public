"""Independent controls for the cut optimizer, including nonessential families."""
import itertools
import json
from pathlib import Path
import random
import legal

def check():
    rng = random.Random(712)
    total = 0
    for m in (1,2,3):
        for q in (1,2,3,4):
            for s in (0,1,2):
                for _ in range(4):
                    W = [[[rng.randint(-1,1) for _ in range(m)]
                          for _ in range(rng.randrange(1,3))] for _ in range(q)]
                    result = legal.analyze(m,W,errors=s//2,erasures=s%2)
                    c = legal.cuts(m,W)
                    if not result["possible"]:
                        a = [legal.Q(v) for v in result["invisible"]]
                        assert any(a) and all(sum(x*y for x,y in zip(a,r))==0
                                              for family in W for r in family)
                    else:
                        # Brute force all count vectors in a sufficient box.
                        best = min(sum(n) for n in itertools.product(range(m+s+1),repeat=q)
                                   if all(v<=max(0,legal.mass(n,t)-s) for t,v in enumerate(c)))
                        assert best==result["total"]
                    total += 1
    assert total == 144
    print(total, "small cut instances passed")
    A = [[[1,0]],[[0,1]],[[1,1]]]
    r = legal.analyze(2,A,errors=2)
    assert (r["total"],r["disjoint_bound"]) == (8,6)
    print("Redundant catalog control: true cost 8, disjoint bound 6")
    B = [[1,0],[1,1],[0,1]]
    assert legal.attack(B,2,errors=1) is not None
    assert legal.attack(B+[[2,1]],2,errors=1) is None
    print("Three readings ambiguous, four protected")
    d = Path(__file__).parent
    p = legal.from_masks(**json.loads((d/"example.json").read_text()))
    assert p["possible"] and p["total"]==9 and p["residual"]==1
    q = legal.from_masks(3,[[1,1,1]],[[1,1,1]],[[1,0,0]])
    x = list(map(legal.Q,q["invisible_input"]))
    assert sum(x)==0 and x[0]==0 and any(x)
    print("Original-coordinate lift passed. Example protected budget:",p["optimal_counts"])

if __name__ == "__main__":
    check()
