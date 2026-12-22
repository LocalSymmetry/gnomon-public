"""Four-view loss changes from final readings of a loop, with no labels.

Pass [groups, 4, 3] PyTorch arrays, ordered by (original, swap, reverse,
both). The three columns are m, D, log M from jspace.outputs. All functions
are floating-point diagnostics. The paper has separate interval checks.
"""
from dataclasses import dataclass
import torch

def _require(x):
    if not isinstance(x,torch.Tensor) or x.ndim!=3 or x.shape[1:]!=(4,3) or x.shape[0]==0:
        raise ValueError('Use shape [groups, 4, 3].')
    if not torch.is_floating_point(x) or not bool(torch.isfinite(x).all()):
        raise ValueError('Supply finite floating-point readings.')
    return x.double()

def _group(v):
    return (v[:,0]-v[:,1]-v[:,2]+v[:,3])/4

def _common(x):
    z=x[:,:,0]/2
    c=torch.logaddexp(z,-z).mean()
    return torch.stack((c,c-x[:,:,2].mean()))

@dataclass(frozen=True)
class Channels:
    common: torch.Tensor             # order: conditional, full
    signed: torch.Tensor             # one signed change per four-view group

    def link(self,repeat=1):
        """One key for each consecutive block of equally sized groups.

        Repeat=2 pairs A-first with B-first. Keep A and B identities
        and the within-group swap order fixed across both presentations.
        """
        if type(repeat) is not int or repeat<=0 or self.signed.numel()%repeat:
            raise ValueError('Use equally many four-view groups for each key.')
        return Channels(self.common,self.signed.reshape(-1,repeat).mean(1))

    def fixed(self,orientation):
        k=torch.as_tensor(orientation,dtype=self.signed.dtype,device=self.signed.device)
        if k.shape!=self.signed.shape or not bool((k.abs()==1).all()):
            raise ValueError('Supply one orientation (+1 or -1) per group.')
        return self.common-(self.signed*k).mean()/2

    def worst(self):
        return self.common+self.signed.abs().mean()/2

    def active_right(self,velocity):
        """Right slope of both worst losses along a differentiable path.

        At a true tie the right slope of |d| is |d'|. Near a tie, floating
        point signs are not certificates. Use intervals for that purpose.
        """
        if self.signed.shape!=velocity.signed.shape:
            raise ValueError('Each variation must have the same groups.')
        v=velocity.signed
        u=torch.where(self.signed==0,v.abs(),self.signed.sign()*v)
        return velocity.common+u.mean()/2

def change(start,end):
    """Report common shifts and signed group shifts relative to start."""
    x,y=_require(start),_require(end)
    if x.shape!=y.shape:raise ValueError('Match groups before comparison.')
    return Channels(_common(y)-_common(x),_group(y[:,:,0]-x[:,:,0]))

def slope(at,velocity):
    """Derivative of the fixed-key channels. Use the signed slopes from the live run."""
    x,v=_require(at),_require(velocity)
    if x.shape!=v.shape:raise ValueError('Match groups and their slopes.')
    m=x[:,:,0]
    c=((torch.sigmoid(m)-.5)*v[:,:,0]).mean()
    return Channels(torch.stack((c,c-v[:,:,2].mean())),_group(v[:,:,0]))

def compose(prefixes,repeat=1):
    """prefixes[i] holds FINAL readings after enabling the first i gates.

    All later writes are off. The model suffix still runs. Prefix zero is
    the reference. Output order for every loss pair is conditional, full.
    """
    rows=[_require(x)for x in prefixes]
    if len(rows)<2:raise ValueError('Supply a reference and a changed model.')
    steps=[change(a,b)for a,b in zip(rows,rows[1:])]
    return _composition(change(rows[0],rows[-1]),steps,repeat)

def mix_orders(values,weights,repeat=1):
    """Compare intervention orders. Values maps frozensets to final readings.

    The empty set and complete set are common. Example weights are
    {(3,1,4):.5,(3,4,1):.5}. Only the intermediate margins are needed
    for the aggregate bound. We use full readings here to also report
    the separate stage costs. Do not average logits before computing loss.
    """
    if not weights:raise ValueError('Supply intervention orders and weights.')
    keys=tuple(weights)
    all_gates=frozenset(keys[0])
    depth=len(all_gates)
    if not depth or any(len(p)!=depth or frozenset(p)!=all_gates for p in keys):
        raise ValueError('Use permutations of the same distinct gates.')
    x=_require(values[frozenset()])
    z=change(x,values[all_gates])
    p=x.new_tensor(list(weights.values()))
    if not bool(torch.isfinite(p).all()) or bool((p<0).any()) or abs(p.sum().item()-1)>1.e-10:
        raise ValueError('Use nonnegative probabilities summing to one.')
    p=p/p.sum()
    steps=[]
    for j in range(depth):
        pairs=[change(values[frozenset(q[:j])],values[frozenset(q[:j+1])]) for q in keys]
        steps.append(Channels(p@torch.stack([s.common for s in pairs]),
                              p@torch.stack([s.signed for s in pairs])))
    return _composition(z,steps,repeat)

def _composition(z,steps,repeat):
    z=z.link(repeat)
    steps=[q.link(repeat)for q in steps]
    d=torch.stack([s.signed for s in steps])
    credits=(d.abs().sum(0)-z.signed.abs()).clamp_min(0)/(2*d.shape[1])
    charges=torch.stack([s.worst()for s in steps])
    separate=charges.sum(0)
    fixed=z.worst()
    torch.testing.assert_close(separate-credits.sum(),fixed)
    order=torch.argsort(credits,descending=True,stable=True)
    # Entry k bounds both objectives when the first k groups in order
    # retain one key and other groups may change their key at each step.
    omitted=torch.cat((credits[order].flip(0).cumsum(0).flip(0),d.new_zeros(1)))
    limits=fixed[None]+omitted[:,None]
    return dict(steps=d,charges=charges,separate=separate,fixed=fixed,
                credit=credits,order=order,bounds=limits,channels=z)

if __name__=='__main__':
    from itertools import product
    torch.manual_seed(1729)
    dtype=torch.float64
    def scores(w):
        m=w[...,0]-w[...,1]
        z=w[...,2:].logsumexp(-1)-w[...,:2].mean(-1)
        mass=w[...,:2].logsumexp(-1)-w.logsumexp(-1)
        return torch.stack((m,z,mass),-1)
    logits=torch.randn(5,3,4,7,dtype=dtype)
    values=scores(logits)
    path=compose(values)
    # Enumerate actual per-view negative log probabilities for all keys.
    def loss(w,k):
        align=w.new_tensor([1,-1,-1,1])
        index=(align*w.new_tensor(k)[:,None]<0).long().unsqueeze(-1)
        return torch.stack([(-q.log_softmax(-1)).gather(-1,index).mean()for q in (w[...,:2],w)])
    delta=torch.randn_like(logits[0])
    _,v=torch.func.jvp(scores,(logits[-1],),(delta,))
    direction=slope(values[-1],v)
    brute=[]
    for key in product([-1,1],repeat=3):
        diff=loss(logits[-1],key)-loss(logits[0],key)
        torch.testing.assert_close(diff,path['channels'].fixed(key))
        brute.append(diff)
        _,der=torch.func.jvp(lambda w:loss(w,key),(logits[-1],),(delta,))
        torch.testing.assert_close(der,direction.fixed(key))
    torch.testing.assert_close(path['fixed'],torch.stack(brute).amax(0))
    linked=compose(values,repeat=3)
    torch.testing.assert_close(linked['fixed'],torch.stack([brute[0],brute[-1]]).amax(0))
    torch.testing.assert_close(linked['channels'].fixed([1]),brute[-1])
    assert bool((linked['fixed']<=path['fixed']+1e-14).all())
    try:
        path['channels'].link(2)
        raise AssertionError('Unequal view counts were accepted.')
    except ValueError:pass
    origin=change(values[-1],values[-1])
    torch.testing.assert_close(origin.active_right(direction),direction.worst())
    assert bool((path['bounds'][1:]<=path['bounds'][:-1]).all())
    # A miniature path in which two different signs each look bad alone.
    a=torch.zeros(1,4,3,dtype=dtype)
    a[:,:,2]=-.5
    a[:,:,1]=torch.log(torch.tensor(2.,dtype=dtype)*torch.expm1(-a[:,:,2]))
    b=a.clone()
    b[:,:,0]=a.new_tensor([1.,-1.,-1.,1.])
    b[:,:,1]=a[:,:,1]+torch.cosh(b[:,:,0]/2).log()
    cancellation=compose([a,b,a])
    torch.testing.assert_close(cancellation['fixed'],torch.zeros(2,dtype=dtype))
    torch.testing.assert_close(cancellation['separate'],torch.ones(2,dtype=dtype))
    outcomes={frozenset():a,frozenset([1]):b,frozenset([2]):b.clone(),frozenset([1,2]):a}
    outcomes[frozenset([2])][:,:,0]*=-1
    joint=mix_orders(outcomes,{(1,2):.5,(2,1):.5})
    torch.testing.assert_close(joint['separate'],joint['fixed'])
    torch.testing.assert_close(mix_orders(outcomes,{(1,2):1})['credit'],cancellation['credit'])
    print('Group channels, all eight fixed keys, slopes, ties and order comparisons passed.')
