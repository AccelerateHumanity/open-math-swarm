# For fixed variance ratio lam = var(g)/var(f), minimise log F(h) - log(F(f)+F(g)) over shapes.
import numpy as np, sys
from math import factorial as F
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]))
ns=[int(v) for v in sys.argv[2].split(',')]; ps=[float(v) for v in sys.argv[3].split(',')]
def V(r):
    d=r[:,None]-r[None,:]; np.fill_diagonal(d,np.inf); return (1/d).sum(1)
def convc(n):
    return [[F(n-i)*F(n-k+i)/(F(n)*F(n-k)) for i in range(k+1)] for k in range(n+1)]
def conv(a,b,W):
    A=np.poly(a);B=np.poly(b)
    C=[sum(W[k][i]*A[i]*B[k-i] for i in range(k+1)) for k in range(len(a)+1)]
    return np.sort(np.roots(C))
def rts(x):
    r=np.concatenate([[0],np.cumsum(np.exp(np.clip(x,-5,5)))]); r=r-r.mean(); return r/np.sqrt((r*r).mean())
def val(x,n,p,lam,W):
    a=rts(x[:n-1]);b=rts(x[n-1:])*np.sqrt(lam);h=conv(a,b,W)
    if np.abs(h.imag).max()>1e-9*np.abs(h).max(): return 5.
    h=h.real
    L=[-np.log((np.abs(V(r))**p).sum())/(p-1) for r in (a,b,h)]
    return L[2]-np.logaddexp(L[0],L[1])
for n in ns:
  W=convc(n)
  for p in ps:
    q=p/(p-1)
    for lam in (1e-2,0.1,0.3,1.0):
        best=(9,None)
        for t in range(10):
            x=rng.normal(size=2*n-2)*rng.choice([.2,.7,1.5])
            r=minimize(val,x,args=(n,p,lam,W),method='Nelder-Mead',options=dict(maxiter=3000*n,maxfev=3000*n,xatol=1e-8,fatol=1e-13))
            if r.fun<best[0]: best=(r.fun,r.x)
        herm=np.log((1+lam)**(q/2)/(1+lam**(q/2)))
        x=best[1]
        print(n,p,lam,'min %.6g hermite-ish %.6g'%(best[0],herm),np.round(rts(x[:n-1]),3),np.round(rts(x[n-1:]),3),flush=True)
