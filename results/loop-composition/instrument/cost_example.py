"""A linear suffix with a nonlinear terminal price. Requires only PyTorch."""
import math
import torch
from price import BinaryHead

def main():
    torch.set_num_threads(1)
    W=torch.tensor([[.5,1.,0.],[-.5,1.,0.],[0.,0.,1.],[0.,0.,-1.]],dtype=torch.double)
    head=BinaryHead(W,(0,1))
    clean=W.new_zeros(3)
    direct=W.new_tensor([0.,1.,0.])
    z,price,gap=head.project(clean,clean,drop=1.)
    torch.testing.assert_close(z,direct)
    assert abs(price-1.)+abs(gap)<1.e-12
    for t in [.1,1.]:
        e=W.new_tensor([t/4])
        arrival=W.new_tensor([0.,t/2,t])
        # The map from early movement into the final state is linear.
        # Its directional derivative equals the actual displacement.
        R=head.price(clean,e,arrival)
        trial=W.new_tensor([0.,1.+math.log(math.cosh(t)),t])
        record=head.balance([clean,arrival/3,arrival/2,arrival],[t/12,t/24,t/8],direct,trial,drop=1.)
        assert abs(R-2.)<1.e-12 and abs(record['residual'])<1.e-12
        assert abs(record['change']+t/4-math.log(math.cosh(t)))<1.e-12
        assert abs(record['turn'])+abs(record['overshoot'])<1.e-12
        assert (record['change']>0)==(t==1.)
        print('Strength',t,'return',R,'change in cost',record['change'])
        print('Returns by step',record['delivered'],'KL charge',record['redistribution'])
    assert head.price(clean,W.new_zeros(1),clean)==0.
    try:head.balance([clean,arrival],[.25],clean,trial,drop=1.)
    except ValueError:pass
    else:raise AssertionError('Accepted an infeasible reference.')
    # The signs of the margin changes alone can change the best schedule.
    for sign,expected in ((1.,'01'),(-1.,'11')):
        slopes=W.new_tensor([[.25,sign*.25],[-.45,-.45]])
        menu=head.schedules(clean,[.3,.3],slopes,drop=1.)
        assert menu['order'][0][1]==expected
        print('Signed margins',menu['margin'],'ranked forecasts',menu['order'])
    # Reuse the plane at the first projected point on all arrivals.
    packets=[clean,arrival,W.new_tensor([.25,.1,0.]),W.new_tensor([0.,1.2,0.])]
    fees=[0.,.25,.37,.04]
    anchor,_,_=head.project(clean,arrival,drop=1.,steps=1)
    for pivot in (clean,anchor):
        prices=head.screen(clean,pivot,packets,fees,drop=1.)
        assert prices['lower'].shape==(4,)
        for h,f,lo in zip(packets,fees,prices['lower']):
            feasible=W.new_tensor([0.,max(float(h[1]),1.+math.log(math.cosh(float(h[2])))),h[2]])
            assert float(lo)<=f+float((feasible-h).norm())+1.e-12
    print('Finite balance and common support checks passed.')

if __name__=='__main__':main()
