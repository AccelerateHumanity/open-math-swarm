# Tests, for projections P (P1=0, rank k), sum_E M_ij <= k/2 + 1/2 sum p_i min(d_i,k), over all sets H (n small)
import numpy as np, itertools, sys
rng=np.random.default_rng(int(sys.argv[1])); 
def viol(P,k):
    n=len(P);p=np.diag(P);M=p[:,None]+p[None,:]-2*P-1;best=(-9,None)
    for m in range(2**n):
        h=np.array([(m>>i)&1 for i in range(n)])
        q=p*(1-h)/2
        T=np.maximum(M-q[:,None]-q[None,:],0);np.fill_diagonal(T,0)
        v=T.sum()/2-k/2-k/2*(p*h).sum()
        if v>best[0]:best=(v,m)
    return best
def proj(X):
    X=X-X.mean(0);Q,_=np.linalg.qr(X);return Q@Q.T
W=-9
for t in range(int(sys.argv[2])):
    n=rng.integers(3,8);k=rng.integers(1,n-1)
    X=rng.normal(size=(n,k))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=viol(proj(X),k)[0]
    s=.3
    for it in range(150):
        Y=X+s*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=viol(proj(Y),k)[0]
        if c>=b:X,b=Y,c
        else:s=max(s*.97,1e-3)
    if b>W-1e-9 or b>1e-9:W=max(W,b);print(n,k,b,viol(proj(X),k)[1],np.round(np.diag(proj(X)),3),flush=True)
