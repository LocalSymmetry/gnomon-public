"""Finite-horizon measurement and realization checks, with a nonlinear example.

Run python3 -B memory_quotient.py [path/to/data/memory.json.gz].
No model inputs or weights. Uses one CPU thread. If no archive is present,
the synthetic tests still run. Exact ranks refer to the stored numbers only.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import gzip
import json
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np


def dyadic(A):
    terms = [[float(z).as_integer_ratio() for z in row] for row in A]
    den = max(q for row in terms for _, q in row)
    W = [[n * (den // q) for n, q in row] for row in terms]
    return W,den


def above(A,bound):
    """Exact smallest singular value > bound via positive Schur complements."""
    W,den = dyadic(A if A.shape[0] <= A.shape[1] else A.T)
    p,q = bound.numerator,bound.denominator
    H = [[q*q*sum(x*y for x,y in zip(w,v))-(i==j)*(p*den)**2
          for j,v in enumerate(W)] for i,w in enumerate(W)]
    while H:
        s = H[0][0]
        if s <= 0:
            return False
        H = [[s*x-r[0]*y for x,y in zip(r[1:],H[0][1:])] for r in H[1:]]
    return True


def rank(A):
    """Rank of the finite dyadic entries via integer row operations."""
    if not A.size:
        return 0
    W,_ = dyadic(A)
    h = 0
    for j in range(len(W[0])):
        pivot = next((i for i in range(h, len(W)) if W[i][j]), None)
        if pivot is None:
            continue
        W[pivot], W[h] = W[h], W[pivot]
        for i in range(h + 1, len(W)):
            v, u = W[h][j], W[i][j]
            if u:
                W[i] = [v * b - u * a for a, b in zip(W[h], W[i])]
        h += 1
    return h


def block(j,p=2):
    return slice(p*j,p*(j+1))


def final_probe_rows(b,V,logq,ell,k,writes):
    """Stack the single margin derivative and one relative partition row per write.

    b=(W_A-W_B)@J, V=(W_outside-(W_A+W_B)/2)@J, for a clamped
    hidden tangent J. logq may be unnormalized outside logits.
    """
    ell,k = np.asarray(ell),np.asarray(k)
    rows = [b]
    for a,g in writes:
        z = np.asarray(logq)+a*ell-g*k
        q = np.exp(z-z.max())
        rows.append((q@V)/q.sum())
    return np.stack(rows)


def realize(S,p=2):
    """S maps raw inputs to observed outputs. Diagonal blocks are invertible."""
    n = len(S)
    L = n//p
    assert n == L*p and S.shape == (n,n)
    T = np.zeros_like(S)
    for j in range(L):
        q = block(j,p)
        assert rank(S[q,q]) == p and not S[:p*j,q].any()
        T[:,q] = S[:,q] @ np.linalg.inv(S[q,q])
        assert np.allclose(T[q,q], np.eye(p),atol=1e-12)
        T[q,q] = np.eye(p)
    M = np.eye(n)-np.linalg.inv(T)
    enc = []
    ranks = []
    defects = []
    singular = []
    for j in range(L):
        q = block(j,p)
        i,k = q.start,q.stop
        # Current output is retained. Column normalization leaves rank
        # unchanged because every column block being rescaled is complete.
        d = rank(S[i:,:k])-p
        rows = M[k:,:i]
        R = T[k:,:i]-T[k:,q]@T[q,:i]
        r = np.linalg.svd(R,compute_uv=False)
        _,s,Vt = np.linalg.svd(rows,full_matrices=False)
        assert d <= min(rows.shape)
        if d:
            assert r[d-1] > 0 and s[d-1] > 0
        enc.append(Vt[:d,:])
        ranks.append(d)
        singular.append(r)
        defects.append(np.linalg.norm(R))
    # Reconstruct every input impulse, avoiding a random trajectory test.
    X = np.eye(n)
    y = X[:p]
    h = np.zeros((0,n))
    output = [y]
    for j in range(L-1):
        q, qn = block(j,p), block(j+1,p)
        old = enc[j]
        nxt = enc[j+1]
        A = nxt[:,:q.start]@old.T
        B = nxt[:,q]
        C = M[qn,:q.start]@old.T
        assert np.allclose(A@old,nxt[:,:q.start],atol=2e-11)
        assert np.allclose(C@old,M[qn,:q.start],atol=2e-11)
        y,h = X[qn]+M[qn,q]@y+C@h, A@h+B@y
        output.append(y)
    err = np.max(np.abs(np.vstack(output)-T))
    assert err < 1e-9
    hankel = rank(S[2*p:,:2*p])
    return T,M,ranks,hankel,singular,err


def toys():
    I = np.eye(2)
    M = np.zeros((8,8))
    M[block(2),block(0)] = I
    T = np.linalg.inv(np.eye(8)-M)
    assert realize(T)[2:4] == ([0,2,0,0],2)
    M[block(3),block(1)] = I
    T = np.linalg.inv(np.eye(8)-M)
    assert realize(T)[2:4] == ([0,2,2,0],4)
    M.fill(0.)
    M[block(3),block(0)] = I
    T = np.linalg.inv(np.eye(8)-M)
    assert realize(T)[2] == [0,2,2,0]
    # Four nonzero fourth lifts with r=exp(-g/8) near one.
    # Denominators of each derivative row are positive, so omit them.
    r = [Fraction(2**20+j,2**20) for j in (1,2,3,4)]
    A = [[x**k-1 for k in range(1,5)] for x in r]
    def det(M):
        if not M:
            return 1
        return sum((-1)**j*h*det([row[:j]+row[j+1:] for row in M[1:]])
                   for j,h in enumerate(M[0]))
    goal = Fraction(1)
    for i,x in enumerate(r):
        goal *= x-1
        for y in r[:i]:
            goal *= x-y
    assert det(A) == goal and goal
    # Full ordinary rank two. Two generic fourth writes exhibit two more directions.
    I = np.eye(4)
    R = final_probe_rows(I[0],I[1:],np.zeros(3),[0,1,0],[1,1,2],
                         [(0,0),(.125,0),(0,.125)])
    assert rank(R[:2]) == 2 and np.linalg.svd(R,compute_uv=False)[-1] > 1e-3
    print("Synthetic tests passed. Clean memory zero, nonlinear third-cut hidden width four.")


def summary(label,values):
    a = np.asarray(values)
    print(label,"min / median / max",*(f"{v:.9g}" for v in (a.min(),np.median(a),a.max())))


def analyze(data):
    n = data["n"]
    records = data["records"]
    assert len(records)==4
    S = np.zeros((n,8,8))
    post = []
    for j,row in enumerate(records):
        q = block(j)
        S[:,q,:q.stop] = np.asarray(row["J"],dtype=float)
        post.append(np.asarray(row["after" if j<3 else "before"],dtype=float))
    details = [realize(s) for s in S]
    ranks = np.asarray([r[2] for r in details])
    print("stored exact extra widths and multiplicities",np.unique(ranks,axis=0,return_counts=True))
    print("two-exit past to two-exit future ranks",np.bincount([r[3] for r in details]))
    summary("normalized matrix reconstruction error",[r[-1] for r in details])
    loss_radius = []
    for cut in [1,2]:
        sigma = np.asarray([r[4][cut] for r in details])
        for i in range(sigma.shape[1]):
            summary(f"cut {cut+1}, clamped singular value {i+1}",sigma[:,i])
        s = np.linalg.svd(S[:,2*cut:,:2*cut+2],compute_uv=False)
        loss_radius.append(s[:,3])
        summary(f"cut {cut+1}, distance to one extra cell or fewer",s[:,3])
    summary("raw distance to loss of either full extra rank",np.minimum(*loss_radius))
    def certified(r):
        return all(above(s[2*j:,:2*j+2],r) for j in (1,2) for s in S)
    for r in [Fraction(272,100000),Fraction(273,100000)]:
        print("all raw rank-loss radii strictly above",float(r),certified(r))
    M = np.asarray([r[1] for r in details])
    for i,j in [(2,0),(3,0),(3,1)]:
        summary(f"M_{i+1}{j+1} norm",np.linalg.norm(M[:,block(i),block(j)],axis=(1,2)))
    # Compare the signed simultaneous pulses in their original units.
    U = np.zeros((n,8))
    U[:,:6] = .02*np.transpose(np.asarray(data["directions"]),(1,0,2)).reshape(n,6)
    predicted = (S@U[...,None])[...,0]
    Y = np.concatenate(post,axis=-1)
    actual = (Y[1]-Y[2])/2
    print("raw pulse relative centered error",np.linalg.norm(predicted-actual)/np.linalg.norm(predicted))
    # Four finite reset paths. The diagnostic below only estimates the
    # first-order contribution of measured reset residuals.
    delta = Y[3:]-Y[:1]
    center = np.stack((delta[0]-delta[1],delta[2]-delta[3]),axis=-1)/.4
    slope = center[:,6:,:]
    predicted = M[:,6:,:2]
    noise = M[:,6:,:6]@center[:,:6,:]-predicted
    print("finite reset: RMS predicted, observed, difference, linear reset leakage")
    print(*(np.mean(a*a)**.5 for a in (predicted,slope,slope-predicted,noise)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for the realization checks.")
    toys()
    candidate = Path(__file__).resolve().parents[1]/"data/memory.json.gz"
    if len(sys.argv)>1:
        candidate = Path(sys.argv[1])
    with gzip.open(candidate, "rt") as fp:
        analyze(json.load(fp))
