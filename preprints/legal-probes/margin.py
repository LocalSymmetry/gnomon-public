"""Rigorous infinity-norm gain intervals for the 30-measurement bank.
NumPy proposes inverses. Integer residuals certify the final inequalities.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb
import numpy as np
from verify import actual_integer_rows, MODES
import legal


def exact_row(C, d, keep, i):
    # z C = e_i and b = z diag(d).
    aug = [list(col)+[int(j == i)] for j,col in enumerate(zip(*(C[k] for k in keep)))]
    E = legal.echelon(aug,27)
    assert len(E) == 26 and 26 not in E
    return [E[j][26] * d[k] for j,k in enumerate(keep)]


def run():
    C, d = actual_integer_rows()
    D = list(combinations(range(30),4))
    assert len(D) == comb(30,4)
    K = np.array([[i for i in range(30) if i not in S] for S in D])
    P = 10**12
    C64, d64 = np.asarray(C,dtype=np.int64), np.asarray(d,dtype=np.int64)
    # Substantial margin to the signed 64-bit limit at every sum and product.
    assert all(abs(x)<10**9 for r in C for x in r)
    assert all(0<x<10**9 for x in d)
    U = [[],[]]
    worst_sig = 1e9
    for low in range(0,len(D),192):
        idx = K[low:low+192]
        V, den = C64[idx], d64[idx]
        A = V / den[:,:,None]
        worst_sig = min(worst_sig, float(np.linalg.svd(A,compute_uv=False)[:,-1].min()))
        # W = Z diag(den)/P approximates the inverse of A.
        R = np.rint(P * np.linalg.inv(A) / den[:,None,:])
        assert np.isfinite(R).all() and np.max(np.abs(R)) < 10**10
        Z = R.astype(np.int64)
        # l1(Z_i) times either entry bound controls dot products and row sums.
        zmax = int(np.abs(Z).sum(axis=2).max())
        assert zmax * max(map(max, (list(map(abs,row)) for row in C))) + P < 2**62
        assert zmax * max(d) < 2**62
        err = Z@V - P*np.eye(26,dtype=np.int64)
        assert int(np.abs(err).max()) < 2**55
        # Bound ||W||_inf and ||I-WA||_inf. Both are scaled by P.
        row = (np.abs(Z)*den[:,None,:]).sum(axis=2)
        loss = np.abs(err).sum(axis=2)
        for k,(r,l) in enumerate(zip(row,loss)):
            S = int(r.max())
            t = int(l.max())
            assert t < P
            high = Q(S, P-t)
            lowbound = Q(S,P+t)
            U[0].append((lowbound,high,low+k,int(r.argmax())))
            j = MODES.index(7)
            U[1].append(((int(r[j])-int(l[j])*high)/P,
                         (int(r[j])+int(l[j])*high)/P,low+k,j))
    print("Computed smallest surviving singular value (numerical only):",format(worst_sig,'.10g'))
    for label,res in zip(["all missing coefficients","x1*x2*x3"],U):
        lo, _, ix, j = max(res,key=lambda a:a[0])
        up = max(x[1] for x in res)
        # Direct rational lower bound on the highlighted question and deletion.
        b = exact_row(C,d,[int(k) for k in K[ix]],j)
        direct = sum(map(abs,b))
        assert direct <= up and lo <= up
        lo = max(lo,direct)
        floor = (lo*1000)//1
        ceil = -((-up*1000)//1)
        print(label,"lower witness",D[ix],"mode",MODES[j],
              "gain enclosure in thousandths:",floor,ceil)
        print(" lower endpoint as a decimal",floor/1000,"upper",ceil/1000)
    print("Certified all",len(D),"deletions. Signed inputs, exact trusted measurements.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable integer checks.")
    run()
