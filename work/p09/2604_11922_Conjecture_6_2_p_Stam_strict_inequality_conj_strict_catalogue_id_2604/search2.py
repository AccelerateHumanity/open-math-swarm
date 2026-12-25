# Counterexample search for g_p(f,g) > 0. For fixed variance ratio lam=var(g)/var(f), minimise
# rho = log F(h) - log(F(f)+F(g)) over root shapes (rho>0 <=> g_p>0). Candidates with rho<1e-6
# are recomputed in 80-digit arithmetic (mpcheck.py).
import numpy as np, sys
from math import factorial as F
from scipy.optimize import minimize
import mpmath as mp, mpcheck
rng=np.random.default_rng(int(sys.argv[1]))
ns=[int(v) for v in sys.argv[2].split(',')]; ps=[float(v) for v in sys.argv[3].split(',')]
lams=[float(v) for v in sys.argv[4].split(',')]; starts=int(sys.argv[5])
def V(r):
    d=r[:,None]-r[None,:]; np.fill_diagonal(d,np.inf); return (1/d).sum(1)
def conv(a,b,W):
    A=np.poly(a);B=np.poly(b)
    C=[sum(W[k][i]*A[i]*B[k-i] for i in range(k+1)) for k in range(len(a)+1)]
    return np.sort(np.roots(C))
def rts(x):
    r=np.concatenate([[0],np.cumsum(np.exp(np.clip(x,-4,4)))]); r=r-r.mean(); return r/np.sqrt((r*r).mean())
def val(x,n,p,lam,W):
    a=rts(x[:n-1]);b=rts(x[n-1:])*np.sqrt(lam);h=conv(a,b,W)
    if np.abs(h.imag).max()>1e-9*np.abs(h).max(): return 5.
    h=h.real
    if np.diff(h).min()<1e-5*np.sqrt(1+lam): return 5.   # unreliable in double precision
    L=[-np.log((np.abs(V(r))**p).sum())/(p-1) for r in (a,b,h)]
    v=L[2]-np.logaddexp(L[0],L[1])
    return v if np.isfinite(v) else 5.
for n in ns:
  W=[[F(n-i)*F(n-k+i)/(F(n)*F(n-k)) for i in range(k+1)] for k in range(n+1)]
  for p in ps:
    for lam in lams:
        best=(np.inf,None)
        for t in range(starts):
            x=rng.normal(size=2*n-2)*rng.choice([.2,.7,1.5])
            r=minimize(val,x,args=(n,p,lam,W),method='Nelder-Mead',options=dict(maxiter=2500*n,maxfev=2500*n,xatol=1e-9,fatol=1e-14))
            if r.fun<best[0]: best=(r.fun,r.x)
        x=best[1]; a=rts(x[:n-1]); b=rts(x[n-1:])*np.sqrt(lam)
        msg=''
        if best[0]<1e-6:
            fa=[mp.mpf(float(z)) for z in a]; fb=[mp.mpf(float(z)) for z in b]; P=mp.mpf(p)
            msg=' mp rho=%s'%mp.nstr(mp.log(mpcheck.F(mpcheck.conv(fa,fb),P)/(mpcheck.F(fa,P)+mpcheck.F(fb,P))),8)
        print(n,p,lam,'min rho %.6g'%best[0],msg,'mingap f %.2g g %.2g'%(np.diff(a).min(),np.diff(b).min()/np.sqrt(lam)),flush=True)
