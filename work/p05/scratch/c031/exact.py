# Two spikes on a plateau: exact lower/upper bounds for the counterexample to Conj 1.1 of 2610.18544
from fractions import Fraction as Q
import numpy as np
def build(L,h,eta,R,out):
    # plateau height 1 on [-out,out]; spikes of width 1 at +-(L..L+1), extra height h
    bp=np.array([-out,-L-1,-L,L,L+1,out],float); ht=np.array([1,1+h,1,1+h,1.])
    F=np.concatenate([[0],np.cumsum(np.diff(bp)*ht)]);P=lambda y:np.interp(y,bp,F)
    A=lambda x,r:(P(x+r)-P(x-r))/(2*r)
    ts=np.geomspace(1e-5,1e4,400001)
    M=lambda x:((1-eta)*A(x,ts)+eta*A(x,ts*R)).max()
    return M,2*(1+h)+2*h
for L,h,out in [(3,1,200),(3,.3,200),(10,1,1000),(3,1,4),(3,1,8)]:
    best=(0,)
    for eta in np.linspace(.01,.4,40):
        for R in [5,20,100,1000,1e5]:
            M,v=build(L,h,eta,R,out)
            m0=M(0.); 
            for s in (L/3,(L+.5)/3,(L+1)/3,L/2):
                ms=M(s); val=(2*(1+h)+2*(1+h-ms)+2*(m0-ms))/v
                if val>best[0]: best=(val,eta,R,s,m0,ms)
    print(L,h,out,best,flush=True)
