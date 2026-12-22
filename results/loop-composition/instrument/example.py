"""Run with python example.py. The model is a deterministic small example."""
import torch
from jspace import live,clamped,close,reset_table,outputs

def main():
    torch.set_num_threads(1)
    g=torch.Generator().manual_seed(82376)
    def sample(*s):return torch.randn(*s,dtype=torch.float64,generator=g)/s[-1]**.5
    tokens,width,T=5,12,4
    x0=sample(tokens,width)
    W=sample(width,width)
    head=sample(7,width)
    pair=(2,4)
    # Token j depends only on the current prefix through j.
    C=torch.ones(tokens,tokens,dtype=W.dtype).tril()
    C/=C.sum(1,keepdim=True)
    def model(inject,post=False):
        x=x0
        for _ in range(T):
            a=torch.tanh(C@x)
            y=a@W.T
            if not post:y=inject(a,y)
            x=torch.tanh(x+y)
            if post:x=torch.cat([x[:-1],inject(x[-1],x[-1])[None]])
            yield head@x[-1]
    gates=[.7,.2,.6,.4]
    schedule=[1.,-.25,.5,.8]
    for r in (1,2):
        U,V=sample(width,r)*.3,sample(width,r)*.3
        tape=live(model,U,V,gates,pair)
        probe=clamped(model,U,tape.pulses,pair,V)
        closed=close(probe,tape,gates,schedule)
        derivative=tape.direction(schedule)
        torch.testing.assert_close(closed[-1],derivative[:2],atol=1.e-11,rtol=1.e-10)
        def actual(t):
            scales=iter(a+t*b for a,b in zip(gates,schedule,strict=True))
            z=list(model(lambda x,y:y+next(scales)*(x@V)@U.T))
            return outputs(z[-1],pair)
        eps=1.e-5
        central=(actual(eps)-actual(-eps))/(2*eps)
        torch.testing.assert_close(central,derivative,rtol=1.e-8,atol=1.e-10)
        assert torch.count_nonzero(tape.prices[-1][:,:-1])==0
        assert torch.count_nonzero(tape.prices[0][:,:-1])>0
        print('Rank',r,'errors from centered differences',*(abs(central-derivative).tolist()))
        if r==1:
            print('Signed read per position at first use',tape.reads[0].flatten().tolist())
            print('Margin pullback per position',tape.prices[0][0].flatten().tolist())
            print('Live contributions to m, D, log M per unit gate change')
            print(tape.by_pass)
    # Probe the last normalized token instead, with two independent
    # external directions and a separate readout after every pulse.
    # Well-scaled answer tilt and common lift in the tiny vocabulary.
    a,b=head[list(pair)]
    tilt=(a-b)/(a-b).square().sum()
    common=(a+b)/2
    lift=common-(common@tilt)*(a-b)
    U=torch.stack((tilt,lift/lift.square().sum()),dim=1)
    probe=clamped(lambda inject:model(inject,True),U,[W.new_zeros(2)for _ in range(T)],pair)
    S=probe.S
    response,B=reset_table(S)
    target=sample(2*T,1)
    target[2:6]=0
    target[6:]=(B@target)[6:]
    # Driving the two intervening readings to zero leaves B41 at exit 4.
    pulse=torch.linalg.solve(S,target)
    torch.testing.assert_close(pulse[-2:],torch.zeros_like(pulse[-2:]),rtol=0,atol=1.e-10)
    torch.testing.assert_close(S[-2:]@pulse,B[-2:,:2]@target[:2])
    print('After both resets, exit one still reaches exit four')
    print(B[-2:,:2])
    print('All tests passed.')

if __name__=='__main__':main()
