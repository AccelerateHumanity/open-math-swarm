# p close to 2: the power iteration in search.py converges like (p-1)^k, far too slowly at p=1.999 (it reported false negatives).
# Here the inner maximum is found by BFGS. Real scalars. value>0 = consistent with the conjecture; the found maximum is a rigorous-type lower bound.
import numpy as np, io, contextlib, sys
from scipy.optimize import minimize
src=open('structured.py').read().split("if sys.argv[1]==")[0]
sys.argv=['x','0','0']; exec(src)
def V(B,p,K=60):
    if p<1.9: K=25
    B=B/np.linalg.norm(B,2); c=1/p-.5; r=1/c; s=np.linalg.svd(B,compute_uv=False); ns=np.log((s**r).sum())/r/c
    def f(x):
        y=B@x;a=np.abs(y)+1e-300;N=(a**p).sum();X=x@x
        return -(np.log(N)/p-.5*np.log(X))/c, -((B.T@(a**(p-1)*np.sign(y)))/N-x/X)/c
    return max(-minimize(f,rng.standard_normal(B.shape[1]),jac=True,method='BFGS',options=dict(maxiter=300)).fun for _ in range(K))-ns
for k in G: spec(G[k],k,out)
out.sort(key=lambda t:t[0]); print("cases",len(out)); [print("%.6f"%o[0],*o[1:]) for o in out[:22]]
