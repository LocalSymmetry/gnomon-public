"""PyTorch probes for a deterministic loop. Pass one question at a time.

run(inject) runs the ordinary model, calling y = inject(x, y) once per
pass, at the same site in temporal order, and returns one vector of
last-token logits per pass. All inputs and outputs remain in the graph.
For a post-normalization write call inject(h, h). See example.py.
"""
from dataclasses import dataclass
import torch

def outputs(logits,pair):
    """Rows m, D and log M. The first two determine the last one."""
    a,b=pair
    if logits.ndim!=1 or not(0<=a<len(logits) and 0<=b<len(logits) and a!=b)or len(logits)<=2:
        raise ValueError("Pass a vocabulary vector and two distinct valid indices.")
    j=torch.arange(len(logits),device=logits.device)
    A,B=logits[a],logits[b]
    outside=logits[(j!=a)&(j!=b)].logsumexp(0)
    ab=torch.logaddexp(A,B)
    return torch.stack((A-B,outside-(A+B)/2,ab-torch.logaddexp(ab,outside)))

def _rows(values,variables):
    """Dense Jacobian rows. Disconnected older observations give zeros."""
    for value in values.reshape(-1).unbind():
        grads=(torch.autograd.grad(value,variables,retain_graph=True,allow_unused=True)
               if value.requires_grad else [None]*len(variables))
        yield tuple(torch.zeros_like(x)if g is None else g for g,x in zip(grads,variables,strict=True))

@dataclass
class Live:
    values: torch.Tensor           # T by 3
    reads: tuple                   # each [*positions, rank]
    pulses: tuple                  # each [*positions, rank]
    prices: tuple                  # each [3, *positions, rank]
    by_pass: torch.Tensor          # 3 by T, direct autograd result
    def direction(self,schedule):
        return self.by_pass@self.by_pass.new_tensor(schedule)

def live(run,U,V,gates,pair):
    """Derivatives on the live suffix for fixed factors U @ V.T."""
    if U.ndim!=2 or V.ndim!=2 or U.shape[1]!=V.shape[1]:
        raise ValueError("U and V must have the same number of columns.")
    g=torch.as_tensor(gates,dtype=U.dtype,device=U.device).detach().clone().requires_grad_()
    if g.ndim!=1 or not len(g):raise ValueError("Supply one independent amplitude per pass.")
    reads=[];pulses=[]
    def inject(x,y):
        b=x@V
        p=g[len(reads)]*b
        reads.append(b)
        pulses.append(p)
        return y+p@U.T
    obs=torch.stack([outputs(v,pair)for v in run(inject)])
    if len(obs)!=len(g)or len(reads)!=len(g):raise ValueError("Expected one injection and observation per pass.")
    partials=list(_rows(obs[-1],pulses+[g]))
    stacked=[torch.stack(rows)for rows in zip(*partials,strict=True)]
    prices=tuple(stacked[:-1])
    direct=stacked[-1]
    signed=torch.stack([(p*b).reshape(3,-1).sum(1)for p,b in zip(prices,reads,strict=True)],1)
    torch.testing.assert_close(direct,signed)
    return Live(obs.detach(),tuple(v.detach()for v in reads),tuple(v.detach()for v in pulses),prices,direct)

@dataclass
class Open:
    values: torch.Tensor
    S: torch.Tensor                # 2T by total number of independent pulse coefficients
    K: torch.Tensor|None           # all later reads by all clamped coefficients

def clamped(run,U,pulses,pair,V=None,max_reads=1024):
    """Capture open-loop S. Specify V for K as well. Dense for small probes.

    Each supplied pulse can have shape [r] or [*positions, r]. Choose
    the same positions as the caller's site. Later pulses are held fixed.
    """
    p=tuple(v.detach().clone().requires_grad_()for v in pulses)
    if not p:raise ValueError("No pulses.")
    if V is not None and sum(x.numel()for x in p)>max_reads:
        raise ValueError("Dense K would be large. Use live() or restrict the experiment.")
    reads=[]
    def inject(x,y):
        a=p[len(reads)]
        if a.shape!=y.shape[:-1]+(U.shape[1],):raise ValueError("Wrong pulse shape.")
        reads.append(x@V if V is not None else None)
        return y+a@U.T
    v=torch.stack([outputs(f,pair)for f in run(inject)])
    if len(reads)!=len(v) or len(v)!=len(p):raise ValueError("Expected one injection and observation per pass.")
    def jac(q):
        return torch.stack([torch.cat([k.reshape(-1)for k in row])for row in _rows(q,p)])
    S=jac(v[:,:2])
    K=None
    if V is not None:
        if any(a.shape!=b.shape for a,b in zip(p,reads,strict=True)):raise ValueError("V does not match the pulses.")
        K=jac(torch.cat([r.reshape(-1)for r in reads]))
    return Open(v.detach(),S,K)

def close(probe,tape,gates,schedule):
    """One open-loop Jacobian predicts a live derivative on the same path."""
    if probe.K is None:raise ValueError("Pass V to clamped().")
    torch.testing.assert_close(probe.values,tape.values)
    def tiled(scales):
        if len(scales)!=len(tape.reads):raise ValueError("Wrong schedule length.")
        return torch.cat([r.new_full((r.numel(),),c)for r,c in zip(tape.reads,scales,strict=True)])
    b=torch.cat([x.reshape(-1)for x in tape.reads])
    p=torch.cat([x.reshape(-1)for x in tape.pulses])
    torch.testing.assert_close(p,tiled(gates)*b)
    GK=tiled(gates)[:,None]*probe.K
    if torch.count_nonzero(GK.triu()).item():raise ValueError("Noncausal or simultaneous feedback.")
    C=torch.eye(len(b),dtype=b.dtype,device=b.device)-GK
    dp=torch.linalg.solve_triangular(C,(tiled(schedule)*b)[:,None],upper=False,unitriangular=True)
    return (probe.S@dp).reshape(-1,2)

def reset_table(S):
    """Return T and B=I-inv(T). Requires two independent controls per exit."""
    if S.ndim!=2 or S.shape[0]!=S.shape[1] or S.shape[0]%2:
        raise ValueError("Expected a square two-by-two block table.")
    n=len(S)//2
    A=S.reshape(n,2,n,2)
    for j in range(n):
        if torch.count_nonzero(A[j,:,j+1:]).item():raise ValueError("A future pulse affects an earlier exit.")
    diag=torch.block_diag(*(A[i,:,i,:]for i in range(n)))
    T=torch.linalg.solve(diag.T,S.T).T
    return T,torch.eye(len(S),dtype=S.dtype,device=S.device)-torch.linalg.inv(T)
