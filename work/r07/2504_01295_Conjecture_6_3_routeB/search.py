import numpy as np
from scipy.optimize import minimize
def best(A,p,sgn,tries,rng):
    n=len(A); I,J=np.nonzero(np.triu(A)); m=len(I)
    def f(v):
        W=np.zeros((n,n)); W[I,J]=v*v; W+=W.T
        l,V=np.linalg.eigh(W); a=np.maximum(l,0); b=np.maximum(-l,0)
        Ep=(a**p).sum()+1e-300; En=(b**p).sum()+1e-300
        g=(V*(a**(p-1)/Ep+b**(p-1)/En))@V.T
        return -sgn*np.log(Ep/En)/(p-1), -sgn*2*p/(p-1)*g[I,J]*2*v
    r=(-9,None)
    for k in range(tries):
        x0=np.ones(m)+.1*rng.normal(size=m) if k%2==0 else rng.random(m)+.02
        s=minimize(f,x0,jac=True,method='L-BFGS-B',options=dict(maxiter=600,ftol=1e-13,gtol=1e-9))
        if -s.fun>r[0]: r=(-s.fun,s.x**2)
    return r
