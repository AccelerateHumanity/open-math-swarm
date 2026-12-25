# minimise rho_p = F(h)/(F(f)+F(g)) - 1, F = (sum |V_i|^p)^(-1/(p-1)), h = f boxplus_n g
import numpy as np, sys
from math import factorial as F
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def V(r):
    d=r[:,None]-r[None,:]; np.fill_diagonal(d,np.inf); return (1/d).sum(1)
def conv(a,b):
    n=len(a); A=np.poly(a);B=np.poly(b)
    C=[sum(F(n-i)*F(n-k+i)/(F(n)*F(n-k))*A[i]*B[k-i] for i in range(k+1)) for k in range(n+1)]
    return np.sort(np.roots(C))
def rts(x):
    r=np.concatenate([[0],np.cumsum(np.exp(x))]); return r-r.mean()
def val(x,n,p):
    x=np.clip(x,-7,7)
    a=rts(x[:n-1]);b=rts(x[n-1:]);h=conv(a,b)
    if np.abs(h.imag).max()>1e-9*np.abs(h).max(): return 5.
    h=h.real
    L=[-np.log((np.abs(V(r))**p).sum())/(p-1) for r in (a,b,h)]
    return L[2]-np.logaddexp(L[0],L[1])
for n in (3,4,5,6):
    for p in (1.02,1.1,1.25,1.5,1.75,1.9,1.98):
        best=(9,None)
        for t in range(24 if n<5 else 14):
            x=rng.normal(size=2*n-2)*rng.choice([.3,1,2.5])
            r=minimize(val,x,args=(n,p),method='Nelder-Mead',options=dict(maxiter=2500,maxfev=2500,xatol=1e-7,fatol=1e-11))
            if r.fun<best[0]: best=(r.fun,np.clip(r.x,-7,7))
        print(n,p,'log ratio min %.6g'%best[0],np.round(best[1][:n-1]-best[1][0],3),np.round(best[1][n-1:]-best[1][0],3),flush=True)
