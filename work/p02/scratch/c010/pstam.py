# search for p-Stam violations, 1<p<2 (arXiv 2604.11922 Conj 5.2)
import numpy as np, math, time
from scipy.optimize import minimize
rng=np.random.default_rng(1)
def conv(a,b):
    n=len(a); A=np.poly(a); B=np.poly(b); f=[math.factorial(i) for i in range(n+1)]
    C=[sum(f[n-i]*f[n-(k-i)]/(f[n]*f[n-k])*A[i]*B[k-i] for i in range(k+1)) for k in range(n+1)]
    r=np.roots(C); return np.sort(r.real), np.abs(r.imag).max()
def Phi(x,p):
    D=x[:,None]-x[None,:]; np.fill_diagonal(D,np.inf); return (np.abs((1/D).sum(1))**p).sum()
def rel(z,n,p):
    z=8*np.tanh(z/8)*1.0
    a=np.concatenate([[0],np.cumsum(np.exp(z[:n-1]))]); b=np.concatenate([[0],np.cumsum(np.exp(z[n-1:]))])
    a-=a.mean(); b-=b.mean()
    c,im=conv(a,b)
    if im>1e-6 or np.diff(c).min()<1e-4*(c[-1]-c[0]): return 1.
    e=-1/(p-1); l=[e*math.log(Phi(v,p)) for v in (a,b,c)]
    return 1-math.exp(l[0]-l[2])-math.exp(l[1]-l[2])
for n in (3,4,5):
    for p in (1.02,1.1,1.3,1.6,1.9):
        best=(9,None)
        for s in range(8):
            r=minimize(rel,rng.normal(0,2,2*n-2),args=(n,p),method='Nelder-Mead',options=dict(maxiter=900,maxfev=900,xatol=1e-7,fatol=1e-13))
            pass
            if r.fun<best[0]: best=(r.fun,8*np.tanh(r.x/8))
        print(n,p,'min relative deficit %.3e'%best[0],np.round(np.exp(best[1]-best[1].max()),4),flush=True)
