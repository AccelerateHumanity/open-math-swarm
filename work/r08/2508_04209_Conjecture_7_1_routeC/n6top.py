"""N6: W=d+1-t on low (needs d_i>=t). 2 tr RL + sum_low |Pi u_i|^2/w_i <= 2m+t(t+1), u_i=(A+I-W)_i|low, Pi=proj on low, perp 1_low, perp R|low.
 also N6opt: exact tr Z_+ (this is N3 maximised over Q)."""
import numpy as np, sys, time
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]));tfix=int(sys.argv[3])
def val(Z,n,t,A,mode):
    V=Z.reshape(n,t);V=V-V.mean(0);q,_=np.linalg.qr(V)
    d=A.sum(1);L=np.diag(d)-A
    B=np.hstack([q[t:],np.ones((n-t,1))]);u,sv,_=np.linalg.svd(B,full_matrices=False);u=u[:,sv>1e-7]
    w=d[t:]+1-t; X=A[t:,t:]+np.eye(n-t);Pi=np.eye(n-t)-u@u.T
    if mode==0: g=(((X-np.diag(w))@Pi)**2/w[:,None]).sum()
    else: g=np.maximum(np.linalg.eigvalsh(Pi@(np.diag(w)-2*X)@Pi),0).sum()
    return d.sum()+t*(t+1)-2*np.trace(q.T@L@q)-g
t0=time.time();best=9;bz=9;c=0
while time.time()-t0<float(sys.argv[2]):
    n=int(rng.integers(3,11));t=tfix or int(rng.integers(1,max(2,n//2)));p=rng.random()
    A=np.triu(rng.random((n,n))<p,1).astype(float);A+=A.T
    o=np.argsort(-A.sum(1));A=A[np.ix_(o,o)]
    if t>=n-1 or A.sum(1)[t:].min()<t: continue
    x0=rng.normal(size=n*t)*(1+3*(rng.random()<.5)*np.repeat(np.arange(n)<t,t))
    r=minimize(val,x0,args=(n,t,A,0),method="L-BFGS-B",options=dict(maxiter=100));c+=1
    if r.fun<best-1e-7:best=r.fun;print("N6",n,t,best,"exact",val(r.x,n,t,A,1),A.astype(int).tolist(),flush=True)
print(c,best)
