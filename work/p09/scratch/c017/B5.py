# (B) again for n=5,6,7, started from the asymmetric vectors s=(-(n-1),1,..,1) where (D) fails
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(3)
def f(x,n,p,P1,P2):
    m=len(P1);w=x[n:n+m]**2;A=np.tensordot(w/w.sum(),P1,1)-1/n;w=x[n+m:]**2;K=np.tensordot(w/w.sum(),P2,1)-1/n
    q=p/(p-1);s=x[:n]-x[:n].mean();s=s/np.abs(s).max()
    w,U=np.linalg.eigh(np.eye(n)-A@A.T)
    if w[0]<1e-7: return 5.
    B=min(1.,1/np.linalg.norm((U*w**-.5)@U.T@K,2))*K
    u=np.linalg.lstsq(A,s,rcond=1e-10)[0];v=np.linalg.lstsq(B,s,rcond=1e-10)[0]
    if abs(A@u-s).max()+abs(B@v-s).max()>1e-7: return 5.
    N=lambda v:np.log((np.abs(v)**p).sum())/p
    return -np.logaddexp(q*(N(s)-N(u)),q*(N(s)-N(v)))
for n in (4,5,6,7):
    for p in (1.05,1.3,1.6,1.9):
        b=9
        for t in range(12):
            m=2*n;P1=np.array([np.eye(n)[rng.permutation(n)] for _ in range(m)]);P2=np.array([np.eye(n)[rng.permutation(n)] for _ in range(m)])
            s=np.ones(n);s[0]=1-n;s=s+rng.normal(size=n)*rng.choice([0,.1,1])
            x=np.concatenate([s,rng.normal(size=2*m)**(1 if t%2 else 3)])
            r=minimize(f,x,args=(n,p,P1,P2),method='Powell',options=dict(maxiter=10))
            if r.fun<b: b=r.fun;xb=r.x
        print(n,p,'min %.3g'%b,np.round((xb[:n]-xb[:n].mean())/abs(xb[:n]-xb[:n].mean()).max(),3),flush=True)
