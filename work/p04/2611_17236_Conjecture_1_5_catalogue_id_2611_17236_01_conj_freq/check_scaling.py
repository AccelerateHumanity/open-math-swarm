"""Numerical sanity check of the scaling step (not part of the proof).
Quenched barrier probability P(max_j(B_j - w_j) <= 10, B_n - w_n in [-1,0]+... | w) by grid
transfer for w = W (random walk with Exp(1)-1 steps) and for the scaled environment
W'_j = theta*(j+W_j) - j, theta = L/tau_{n+1}, with L = n + A sqrt(n).
The proof says log(ratio) stays O(1) (tight in n for fixed A)."""
import numpy as np
from scipy.signal import fftconvolve
def logp(w, dx=0.05, depth=None):
    n=len(w)-1; depth=depth or 6*np.sqrt(n)+20
    m=int(depth/dx); g=10-np.arange(m)*dx              # position minus barrier path, decreasing
    r=int(7/dx); k=np.arange(-r,r+1)*dx
    p=np.zeros(m); p[int(round(10/dx))]=1/dx; lg=0.
    for j in range(1,n+1):
        s=w[j]-w[j-1]                                    # Q_j = Q_{j-1}+N(0,1)-s
        rr=int((7+abs(s))/dx); kk=np.arange(-rr,rr+1)*dx
        ker=np.exp(-(kk-s)**2/2)/np.sqrt(2*np.pi)*dx   # g decreases with index
        p=np.maximum(fftconvolve(p,ker)[rr:rr+m],0)
        t=p.sum()*dx; lg+=np.log(t); p/=t
    sel=(g<=0)&(g>=-1); return lg+np.log(p[sel].sum()*dx)
rng=np.random.default_rng(1)
for n in (100,400,1600):
    for A in (-2,0,2):
        out=[];ref=[]
        for _ in range(12):
            t=np.concatenate([[0],np.cumsum(rng.exponential(size=n+1))])
            W=t[:n+1]-np.arange(n+1); th=(n+A*np.sqrt(n))/t[n+1]
            a=logp(W); b=logp(th*t[:n+1]-np.arange(n+1)); out.append(b-a); ref.append(a)
        o=np.array(out); print(n,A,"log p mean %.2f"%np.mean(ref),"log ratio mean %.2f sd %.2f max|.| %.2f"%(o.mean(),o.std(),abs(o).max()),flush=True)
