# maximise min_i |F_i(1)| over critical points; conjectured max H_{d-1}
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(1)
x,w=np.polynomial.legendre.leggauss(12); t=(x+1)/2; w=w/2
def vals(c):
    n=len(c); P=1-t[:,None,None]*(c[:,None]/c[None,:]); 
    for i in range(n): P[:,i,i]=1
    return np.abs(w@P.prod(axis=2))
def soft(u,p):
    n=len(u)//2; c=np.exp(u[:n]+1j*u[n:]); v=np.maximum(vals(c),1e-12)
    m=v.min(); return -(np.log(m)-np.log(np.mean((v/m)**-p))/p)
for d in range(3,11):
    n=d-1; H=sum(1/k for k in range(1,d)); best=0
    for r in range(60 if d<8 else 30):
        u=np.concatenate([rng.normal(0,.7,n),rng.uniform(0,2*np.pi,n)])
        for p in (4,30,300):
            u=minimize(soft,u,args=(p,),method='BFGS',options={'maxiter':300}).x
        m=vals(np.exp(u[:n]+1j*u[n:])).min()
        if m>best: best=m;bu=u
    c=np.exp(bu[:n]+1j*bu[n:]); print(d,'H',H,'best',best,'ABOVE' if best>H+1e-6 else '',np.round(c/c[0],4),flush=True)
