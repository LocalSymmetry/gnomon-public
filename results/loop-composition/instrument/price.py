"""Directional prices and exact finite identities, evaluated in floating point.

One prompt at a time. Use final states immediately before a fixed affine head.
The terminal action can move in any hidden direction. This small probe does
not certify rounding or global feasibility. See code/account_bound.py for the
integer audit and panel/identity.md for the general restricted-plane theorem.
"""
from dataclasses import dataclass
import torch

@dataclass
class Observation:
    margin: torch.Tensor
    outside: torch.Tensor
    loglaw: torch.Tensor
    gradient: torch.Tensor

class BinaryHead:
    """A fixed vocabulary head. Targets preserve the margin and decrease D."""
    def __init__(self,W,pair,bias=None):
        a,b=pair
        if W.ndim!=2 or not (0<=a<len(W) and 0<=b<len(W) and len(W)>2 and a!=b):
            raise ValueError('Supply vocabulary rows and two distinct valid token IDs.')
        W=W.detach().double()
        self.ids=torch.arange(len(W),device=W.device)
        mask=(self.ids!=a)&(self.ids!=b)
        self.c=W[a]-W[b]
        if not torch.isfinite(W).all() or not bool(self.c.norm()>0):
            raise ValueError('Expected finite weights and a nonzero answer contrast.')
        self.u=self.c/(self.c@self.c)
        self.rows=W[mask]-(W[a]+W[b])/2
        if bias is None:bias=W.new_zeros(len(W))
        bias=bias.detach().to(W)
        if bias.shape!=(len(W),) or not torch.isfinite(bias).all():
            raise ValueError('Bias must have one finite value per vocabulary item.')
        self.bias=bias[mask]-(bias[a]+bias[b])/2
        self.offset=bias[a]-bias[b]

    def _state(self,x):
        if x.shape!=self.c.shape or not torch.isfinite(x).all():
            raise ValueError('Supply one finite hidden vector.')
        return x.detach().to(self.c)

    def perpendicular(self,x):
        return x-self.u*(self.c@x)

    def observe(self,x):
        x=self._state(x)
        r=self.rows@x+self.bias
        law=torch.log_softmax(r,0)
        return Observation(self.c@x+self.offset,r.logsumexp(0),law,law.exp()@self.rows)

    def price(self,clean,proposal,jvp):
        """Return per early unit for a positive D drop at unchanged margin.

        jvp is the suffix directional derivative IN the proposed direction.
        Do not multiply by the proposal a second time. A zero offer is idle.
        """
        q=self.perpendicular(self.observe(clean).gradient)
        if q.norm()<1.e-12:raise ValueError('The two output gradients are dependent.')
        jvp=self._state(jvp)
        cost=proposal.detach().double().norm()
        if not torch.isfinite(cost):raise ValueError('Invalid pulse.')
        if cost==0:return 0.
        return float(-(q@jvp)/(q.norm()*cost))

    def project(self,clean,incoming,drop=.1,steps=2):
        """Successively project the SAME incoming point using updated tangents.

        Returns a suggested point, a numerical lower bound on the needed
        distance, and the signed residual in D. A positive residual needs
        further repair. Never use this diagnostic as a finite certificate.
        """
        if not (drop>0 and steps>=1):raise ValueError('Positive drop and steps required.')
        x,h=self._state(clean),self._state(incoming)
        goal=self.observe(x).outside-drop
        b=h+self.u*(self.c@(x-h))
        y=x
        for _ in range(steps):
            info=self.observe(y)
            q=self.perpendicular(info.gradient)
            if q.norm()<1.e-12:raise ValueError('Degenerate support.')
            need=torch.clamp(info.outside-goal+info.gradient@(b-y),min=0.)
            y=b-q*(need/(q@q))
        return y,float((y-h).norm()),float(self.observe(y).outside-goal)

    def screen(self,clean,anchor,arrivals,lengths,drop=.1):
        """Lower prices using two projections per arrival and a shared plane.

        Each length includes ALL early actions on that route. The returned
        tensors are diagnostics. Rule out a route only against a feasible
        upper bound with a margin large enough to cover numerical errors.
        """
        if len(arrivals)!=len(lengths) or not len(arrivals) or not drop>0:
            raise ValueError('Provide at least one arrival, a fee per route and a positive target.')
        x,a=self._state(clean),self._state(anchor)
        h=torch.stack([self._state(p) for p in arrivals])
        fees=self.c.new_tensor([float(v)for v in lengths])
        if not torch.isfinite(fees).all() or (fees<0).any():raise ValueError('Invalid fees.')
        info=self.observe(a)
        g=info.gradient
        reach=self.perpendicular(g).norm()
        if reach<1.e-12:raise ValueError('Degenerate plane.')
        m=(x-h)@self.c
        raw=(info.outside-self.observe(x).outside+drop)+(h-a)@g+(g@self.u)*m
        tilt=m/self.c.norm()
        shortfall=raw.clamp_min(0.)/reach
        return dict(tilt=tilt,shortfall=shortfall,lower=fees+torch.hypot(tilt,shortfall))

    def balance(self,states,lengths,direct_point,trial_point,drop=.1,atol=1.e-8):
        """Itemize a finite change against a supplied direct contact point.

        states[s] is the FINAL incoming vector reached with the first s
        interventions enabled, all remaining writes off. The first is clean.
        lengths[s] is the norm of the actual intervention that made the
        transition states[s] -> states[s+1], measured at its own site.
        Both points include the final correction. Requires an active direct
        outside constraint and an unchanged final answer margin.
        """
        if len(states)!=len(lengths)+1 or len(states)<2 or not drop>0 or not atol>0:
            raise ValueError('Provide both endpoints, one fee per difference and a positive drop and tolerance.')
        seq=torch.stack([self._state(x)for x in states])
        a,b=self._state(direct_point),self._state(trial_point)
        h,k=seq[0],seq[-1]
        fees=self.c.new_tensor([float(r)for r in lengths])
        if (fees<0).any() or not torch.isfinite(fees).all():raise ValueError('Invalid length.')
        x,y,z=self.observe(h),self.observe(a),self.observe(b)
        limit=x.outside-drop
        if max(abs(y.margin-x.margin),abs(z.margin-x.margin),abs(y.outside-limit),z.outside-limit)>atol:
            raise ValueError('Endpoints miss the target or the direct ceiling is slack.')
        q=self.perpendicular(y.gradient)
        if q.norm()<1.e-12 or (a-h).norm()<1.e-12:raise ValueError('Degenerate reference.')
        mu=q.norm().reciprocal()
        n=-mu*q
        if (n-(a-h)/(a-h).norm()).norm()>atol:
            raise ValueError('Direct point fails the supporting-normal test.')
        delivered=torch.diff(seq,dim=0)@n
        v=b-k
        angle=v.norm()-n@v
        kl=y.loglaw.exp()@(y.loglaw-z.loglaw)
        slack=limit-z.outside
        change=fees.sum()+v.norm()-(a-h).norm()
        predicted=(fees-delivered).sum()+angle+mu*(kl+slack)
        return dict(early=fees.tolist(),delivered=delivered.tolist(),turn=float(angle),
                    kl=float(kl),redistribution=float(mu*kl),overshoot=float(mu*slack),
                    change=float(change),residual=float(change-predicted))

    def schedules(self,clean,fees,slopes,drop=.1):
        """Rank each binary schedule for a short loop in the tangent model.

        fees[i] is the unscaled norm of a write on the clean trajectory.
        slopes[:,i] is its signed effect on (m,D), including the whole suffix.
        For a live trace with all gates zero, use tape.by_pass[:2,:-1].
        Returns an estimate, never a certificate for the nonlinear model.
        """
        if not drop>0:raise ValueError('Expected a positive requested decrease in D.')
        e=self.c.new_tensor([float(x)for x in fees])
        s=slopes.detach().to(self.c)
        if s.shape!=(2,len(e)) or not len(e) or not torch.isfinite(s).all():
            raise ValueError('Supply two rows of signed slopes and one fee per early exit.')
        if not torch.isfinite(e).all() or bool((e<0).any()):raise ValueError('Invalid fee.')
        g=self.observe(clean).gradient
        q=self.perpendicular(g).norm()
        if q<1.e-12:raise ValueError('The terminal gradients are dependent.')
        a=s[0]/self.c.norm()
        b=((g@self.u)*s[0]-s[1])/q
        beta=drop/q
        # Enumerate only short loops. Complexity is exponential in gate count.
        import itertools
        order=[]
        for mask in itertools.product((0,1),repeat=len(e)):
            t=e.new_tensor(mask)
            residual=(beta-b@t).clamp_min(0.)
            price=e@t+torch.hypot(a@t,residual)
            order.append((float(price),''.join(map(str,mask))))
        return dict(margin=a.tolist(),benefit=b.tolist(),beta=float(beta),
                    fees=e.tolist(),order=sorted(order))
