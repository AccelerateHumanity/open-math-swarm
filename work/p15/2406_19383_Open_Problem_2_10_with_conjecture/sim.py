"""Checks of the proof: (1) exact one-step inequality on a grid, for a deliberately bad nonlinear h;
(2) simulation of the last zero before time T, for a supercritical and a subcritical walk."""
import numpy as np
def U(B,n,s): return n/(B*n+s*s)
def h(y):  # h(1/2)=1/2, h'(1/2)=0.7, asymmetric, discontinuous away from 1/2
    x=y-.5
    return np.where(np.abs(x)<.1,.5+.7*x+1.5*x*x,np.where(x>0,.55,.42))
a,d=.6,.1   # |y-1/2|<d: h-1/2 = x(.7+1.5x), ratio >= .55 at x=-.1, so shrink d
d=.06
B=max(1,4/(2*a-1)); c=1/(72*B*B); C=2*(B+3)/d**4
N=int(max(B+1,B/d**2+1))+1
bad=0; m=-1e9
for n in list(range(N,N+60))+[2*N,5*N,20*N]:
    s=np.arange(-n,n+1,2,dtype=float); H=h((1+s/n)/2)
    lhs=H*U(B,n+1,s+1)+(1-H)*U(B,n+1,s-1)
    rhs=U(B,n,s)-np.where(s*s<=B*n,c/n,0)+C/n**2
    bad+=(lhs>rhs).sum()
    cone=np.abs(s)<d*n
    m=max(m,(n*(lhs-U(B,n,s)))[cone].max())
print("violations",bad,"max n*(E dU) in cone (should be <0)",m)
rng=np.random.default_rng(1)
def lastzero(eta,T=100000,R=4000):
    S=np.zeros(R); last=np.zeros(R)
    for n in range(T):
        x=S/n/2 if n else S*0
        P=np.clip(.5+eta*x+(1.5*x*x if eta>.5 else 0),.1,.9)
        S+=np.where(rng.random(R)<P,1,-1)
        last[S==0]=n+1
    return [(last>t).mean() for t in (10,100,1000,10000,50000)]
print("eta=.8  P(zero after t):",lastzero(.8)); print("eta=.3  P(zero after t):",lastzero(.3))
