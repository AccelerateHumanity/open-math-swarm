# LP best x for each alpha (1), search P maximizing the min
import numpy as np, sys,time
from scipy.optimize import linprog
rng=np.random.default_rng(int(sys.argv[1]))
def val(X,m,r,al,full=False):
    X=X-X.mean(0);Q,_=np.linalg.qr(X);n=len(X);P0=Q[:,:m]@Q[:,:m].T;P1=Q[:,m:]@Q[:,m:].T
    th=np.diag(P0);ph=np.diag(P1);d=ph+al*th/2;p=ph+th
    I,J=np.triu_indices(n,1);e=len(I);M=(d[:,None]+d[None]-2*P1-al*P0-1)[I,J]
    Mp=(p[:,None]+p[None]-2*P1-2*P0-1-(th[:,None]+th[None])/2)[I,J]
    c=np.r_[-.5*n*(d-d.mean()),.5*(1-abs(M))]
    A=np.zeros((2*e,n+e));R=np.arange(e)
    A[R,I]=1;A[R,J]=-1;A[R,n+R]=-1;A[e+R,I]=-1;A[e+R,J]=1;A[e+R,n+R]=-1
    q=linprog(c,A_ub=A,b_ub=np.zeros(2*e),bounds=[(-3,3)]*n+[(0,None)]*e,method='highs')
    v=np.maximum(Mp,0).sum()+q.fun-(m+r)*(r+1)/2
    return (v,q.x[:n],ph,th) if full else v
for al in [0,1,2]:
  for (m,r) in [(1,1),(2,1),(1,2),(5,1)]:
    B=-9
    for rep in range(3):
        n=rng.integers(m+r+1,m+r+4)
        X=rng.normal(size=(n,m+r))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=val(X,m,r,al);s=.3
        for it in range(400):
            Y=X+s*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=val(Y,m,r,al)
            if c>=b:X,b=Y,c
            else:s=max(s*.98,1e-4)
        B=max(B,b)
    print(al,m,r,B,flush=True)
