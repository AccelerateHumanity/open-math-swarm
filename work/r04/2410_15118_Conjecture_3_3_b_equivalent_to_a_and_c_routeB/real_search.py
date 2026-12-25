"""Search for a real counterexample: minimise over real B (N x d) max_{|x|=1}||Bx||_p / ||B||_{S_r}, alternating maximisation / subgradient step."""
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]))
def mx(B,p,n,X=None):
    d=B.shape[1]; X=rng.normal(size=(n,d)) if X is None else np.vstack([X,rng.normal(size=(n,d))]); X/=np.linalg.norm(X,axis=1)[:,None]
    for _ in range(150):
        T=X@B.T; X=(np.sign(T)*np.abs(T)**(p-1))@B; X/=np.linalg.norm(X,axis=1)[:,None]
    v=(np.abs(X@B.T)**p).sum(1)**(1/p); return v,X
import time
t0=time.time(); best={}
while time.time()-t0<400:
    p=rng.choice([1.5,1.6,1.75,1.9,1.97]); d=rng.integers(2,5); N=d+rng.integers(0,4); r=2*p/(2-p)
    B=rng.normal(size=(N,d)); X=None; lr=.1; cur=9
    for it in range(250):
        s=np.linalg.svd(B,compute_uv=False); sr=(s**r).sum()**(1/r); B/=sr
        v,X=mx(B,p,30,X); o=np.argsort(-v); X=X[o[:30]]; v=v[o]
        m=v[0]; best_run=min(cur,m); cur=best_run
        U,s,Vt=np.linalg.svd(B,full_matrices=False); G=(U*s**(r-1))@Vt
        w=np.exp((v[:30]-m)*400); w/=w.sum(); T=X@B.T
        g=((np.sign(T)*np.abs(T)**(p-1)*w[:,None]).T@X)*m**(1-p)-m*G
        B=B-lr*.98**it*g/(np.linalg.norm(g)+1e-12)*np.linalg.norm(B)
    off=np.sort(np.abs(B).ravel())[::-1]
    k=(p,N,d); 
    if cur<best.get(k,(9,))[0]: best[k]=(cur,)
for k in sorted(best): print(k,round(best[k][0],6))
