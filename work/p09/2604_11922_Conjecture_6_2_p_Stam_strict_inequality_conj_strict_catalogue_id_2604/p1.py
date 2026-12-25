# p -> 1 regime: minimise max(Delta_f, Delta_g), Delta = log Phi_1(f) - log Phi_1(h)
import numpy as np, sys
from math import factorial as F
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
P=float(sys.argv[2]) if len(sys.argv)>2 else 1.0
def V(r):
    d=r[:,None]-r[None,:]; np.fill_diagonal(d,np.inf); return (1/d).sum(1)
def conv(a,b):
    n=len(a); A=np.poly(a);B=np.poly(b)
    C=[sum(F(n-i)*F(n-k+i)/(F(n)*F(n-k))*A[i]*B[k-i] for i in range(k+1)) for k in range(n+1)]
    return np.sort(np.roots(C))
def rts(x):
    r=np.concatenate([[0],np.cumsum(np.exp(x))]); return r-r.mean()
def val(x,n):
    x=np.clip(x,-6,6)
    a=rts(x[:n-1]);b=rts(x[n-1:])*np.exp(x[-1]) if False else rts(x[n-1:]);h=conv(a,b)
    if np.abs(h.imag).max()>1e-9*np.abs(h).max(): return 5.
    h=h.real
    L=[np.log((np.abs(V(r))**P).sum()) for r in (a,b,h)]
    return max(L[0]-L[2],L[1]-L[2])
for n in (3,4,5,6,8):
    best=(9,None)
    for t in range(20):
        x=rng.normal(size=2*n-2)*rng.choice([.3,1,2.5])
        r=minimize(val,x,args=(n,),method='Nelder-Mead',options=dict(maxiter=4000,maxfev=4000,xatol=1e-8,fatol=1e-12))
        if r.fun<best[0]: best=(r.fun,np.clip(r.x,-6,6))
    x=best[1]; print(n,'min max Delta %.6g'%best[0],np.round(rts(x[:n-1]),3),np.round(rts(x[n-1:]),3),flush=True)
