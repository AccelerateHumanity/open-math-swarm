# fractional version: P,H,t: min over theta
import numpy as np, sys
from scipy.optimize import linprog
rng=np.random.default_rng(int(sys.argv[1]))
def proj(X):
    X=X-X.mean(0);Q,_=np.linalg.qr(X);return Q@Q.T
def val(P,k,h,t):
    n=len(P);p=np.diag(P);I,J=np.triu_indices(n,1);m=len(I);M=(p[I]+p[J]-2*P[I,J]-1)
    A=np.zeros((m,n+m));A[range(m),I]=-.5;A[range(m),J]=-.5;A[range(m),n+np.arange(m)]=-1
    c=np.r_[np.full(n,t/2),np.ones(m)]
    b=[(0,0) if h[i] else (0,1) for i in range(n)]+[(0,None)]*m
    r=linprog(c,A_ub=A,b_ub=-M,bounds=b,method='highs')
    return r.fun-(k*(t+1)+h.sum()*(k-t))/2, r.x[:n]
W=-9
for it0 in range(10**9):
    n=rng.integers(3,9);k=rng.integers(1,n-1);r=rng.integers(0,k);h=np.arange(n)<r;t=rng.choice([rng.random()*k,rng.integers(0,k+1)])
    X=rng.normal(size=(n,k))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=val(proj(X),k,h,t)[0]
    s=.3
    for it in range(400):
        Y=X+s*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=val(proj(Y),k,h,t)[0]
        if c>=b:X,b=Y,c
        else:s=max(s*.97,1e-4)
    if b>W+1e-6 or b>1e-7:
        W=max(W,b);v,th=val(proj(X),k,h,t);print(n,k,'r',r,'t',round(t,3),b,'p',np.round(np.diag(proj(X)),3),'th',np.round(th,3),flush=True)
