import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]))
def val(X,k,r):
    X=X-X.mean(0);Q,_=np.linalg.qr(X);P=Q@Q.T;n=len(P);p=np.diag(P)
    # U0: combos vanishing on H
    if r:
        _,s,V=np.linalg.svd(Q[:r]);Q0=Q@V[r:].T
    else:Q0=Q
    th=(Q0**2).sum(1)
    T=np.maximum(p[:,None]+p[None]-2*P-1-th[:,None]/2-th[None]/2,0);np.fill_diagonal(T,0)
    return T.sum()/2-k*(r+1)/2,p,th
W={}
import time;T0=time.time()
while time.time()-T0<100:
    n=rng.integers(3,11);k=rng.integers(1,n-1);r=rng.integers(0,k+1)
    if k>=n:continue
    X=rng.normal(size=(n,k))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=val(X,k,r)[0]
    s=.3
    for it in range(1500):
        Y=X+s*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=val(Y,k,r)[0]
        if c>=b:X,b=Y,c
        else:s=max(s*.98,1e-4)
    if b>W.get((k,r),-9)+1e-4:
        W[k,r]=b
for q in sorted(W):print(q,W[q])
