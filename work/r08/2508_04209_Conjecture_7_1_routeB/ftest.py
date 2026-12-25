# F(P,G) = sum_{i!=j nonadj}(min(p)-P_ij)^2 + sum_{adj}(1-max(p)+P_ij)^2   vs  R = sum_{top k}(k-d_i)_+
# exact identity: k(k+1)-2 sum_E M = F + cutslack.
import numpy as np, networkx as nx, sys, time
from networkx.generators.atlas import graph_atlas_g
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2])
def F(P,A):
    p=np.diag(P); mi=np.minimum.outer(p,p); ma=np.maximum.outer(p,p)
    X=np.where(A>0,1-ma+P,mi-P); np.fill_diagonal(X,0); return (X**2).sum()
def R(A,k):
    d=np.sort(A.sum(1))[::-1]; return np.maximum(k-d[:k],0).sum()
def topP(A,k):
    n=len(A); L=np.diag(A.sum(1))-A+1e-9*0; L=L-100*np.ones((n,n))
    w,V=np.linalg.eigh(L); V=V[:,-k:]; return V@V.T
mn=9
for g in graph_atlas_g()[2:]:
    A=nx.to_numpy_array(g); n=len(A)
    for k in range(1,n):
        P=topP(A,k); v=F(P,A)-R(A,k)
        p=np.diag(P);M=p[:,None]+p[None]-2*P-1;S=k*(k+1)-(A*M).sum()
        assert S-F(P,A)>-1e-8
        if v<mn-1e-9: mn=v; print("eig",n,k,v,sorted(d for _,d in g.degree()),flush=True)
t=time.time(); 
for center in (1,0):
  best=9;t=time.time()
  while time.time()-t<T:
    n=rng.integers(2,8); k=rng.integers(1,n)
    def PP(x):
        X=x.reshape(n,k)
        if center: X=X-X.mean(0)
        Q=np.linalg.qr(X)[0]; return Q@Q.T
    x=rng.normal(size=n*k); A=np.triu(rng.random((n,n))<rng.random(),1)*1.; A=A+A.T
    for it in range(4):
        r=minimize(lambda x:F(PP(x),A),x,method='L-BFGS-B',options={'maxiter':60}); x=r.x
        P=PP(x); cur=F(P,A)-R(A,k); ch=False
        for i in range(n):
            for j in range(i):
                A[i,j]=A[j,i]=1-A[i,j]; c=F(P,A)-R(A,k)
                if c<cur-1e-9: cur=c; ch=True
                else: A[i,j]=A[j,i]=1-A[i,j]
        if not ch: break
    if cur<best-1e-9: best=cur; print("proj",center,n,k,cur,A.sum(1),np.round(np.diag(P),3),flush=True)
  print(center,best)
