"""N5: R proj rank t, R1=0, T a t-set, H graph on low=T^c, R' = proj onto span of R's columns restricted to low (plus 1_low irrelevant).
 sum_{pairs touching T}(M^R)_+ + tr R L_H <= t(t+1)/2 + 1/2 tr R' L_H (D_H+1)^{-1} L_H ?"""
import numpy as np, sys, time
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]))
def val(Z,n,t,AH):
    V=Z.reshape(n,t);V=V-V.mean(0);q,_=np.linalg.qr(V);R=q@q.T;r=np.diag(R)
    M=r[:,None]+r[None]-2*R-1
    s=np.maximum(M[:t,t:],0).sum()+np.maximum(M[:t,:t][np.triu_indices(t,1)],0).sum()
    h=AH.sum(1);LH=np.diag(h)-AH;low=q[t:]
    u,sv,_=np.linalg.svd(low,full_matrices=False);u=u[:,sv>1e-7]
    return t*(t+1)/2+.5*((LH@u)**2/(h+1)[:,None]).sum()-s-np.trace(low.T@LH@low)
t0=time.time();best=9;c=0
while time.time()-t0<float(sys.argv[2]):
    n=int(rng.integers(3,10));t=int(rng.integers(1,n-1));l=n-t;p=rng.random()
    AH=np.triu(rng.random((l,l))<p,1).astype(float);AH+=AH.T
    r=minimize(val,rng.normal(size=n*t)*(1+3*(rng.random()<.5)*np.repeat(np.arange(n)<t,t)),args=(n,t,AH),method="L-BFGS-B",options=dict(maxiter=150));c+=1
    if r.fun<best-1e-7:best=r.fun;print(n,t,best,AH.astype(int).tolist(),flush=True)
print(c,best)
