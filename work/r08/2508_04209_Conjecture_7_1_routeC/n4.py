"""N4: for orthogonal projections R (rank t), Q (rank s), RQ=0, both killing 1, k=s+t:
 2 tr RL + tr Q(D-2A) <= 2m + k(t+1).   Gives sum_k lambda <= m+k/2+1/2 sum min(mu_i,k), mu=eig of compression of D."""
import numpy as np, random, time, networkx as nx, sys
from networkx.generators.atlas import graph_atlas_g
def eigP(A):
    n=len(A);d=A.sum(1);L=np.diag(d)-A;w,V=np.linalg.eigh(L-1000*np.ones((n,n)));V=V[:,::-1];w=w[::-1]
    r=9;b=None
    for k in range(1,n):
        mu=np.linalg.eigvalsh(V[:,:k].T@(d[:,None]*V[:,:k]))
        x=d.sum()/2+k/2+.5*np.minimum(mu,k).sum()-w[:k].sum()
        if x<r:r=x;b=k
    return r,b
def arb(A,t,s,it=60):
    # coordinate ascent: V=[VR,VQ]; maximise tr VR'B1VR+tr VQ'B2VQ via polar iterations (shifted => monotone)
    n=len(A);d=A.sum(1);B1=2*(np.diag(d)-A);B2=np.diag(d)-2*A
    c=4*n;J=1000*np.ones((n,n));B1=B1+c*np.eye(n)-0*J;B2=B2+c*np.eye(n)
    C=np.eye(n)-1/n;V=np.linalg.qr(C@np.random.randn(n,s+t))[0]
    for _ in range(it):
        W=C@np.hstack([B1@V[:,:t],B2@V[:,t:]]);u,_,vt=np.linalg.svd(W,full_matrices=False);V=u@vt
    val=np.trace(V[:,:t].T@B1@V[:,:t])+np.trace(V[:,t:].T@B2@V[:,t:])-c*(s+t)
    return d.sum()+(s+t)*(t+1)-val
if __name__=="__main__":
  w=9
  for g in graph_atlas_g()[2:]:
    r,b=eigP(nx.to_numpy_array(g))
    if r<w-1e-9:w=r;print("eig",g.edges(),b,r)
  print("atlas eig min",w,flush=True)
  w=9
  for g in graph_atlas_g()[2:]:
    A=nx.to_numpy_array(g);n=len(A)
    for _ in range(3):
      k=random.randint(1,n-1);t=random.randint(0,k);x=arb(A,t,k-t)
      if x<w-1e-9:w=x;print("arb",g.edges(),t,k-t,x,flush=True)
  t0=time.time()
  best=9
  while time.time()-t0<240:
    n=random.randint(6,16);p=random.random();A=np.triu(np.random.rand(n,n)<p,1).astype(float);A=A+A.T
    f,b=eigP(A);bad=0
    while bad<150:
        B=A.copy()
        for _ in range(random.randint(1,3)):
            i,j=random.sample(range(n),2);B[i,j]=B[j,i]=1-B[i,j]
        f2,b2=eigP(B)
        if f2<=f:
            bad=0 if f2<f-1e-9 else bad+1;A=B;f=f2;b=b2
        else:bad+=1
    if f<best-1e-9:best=f;print("hill",f,n,b,flush=True)
    for _ in range(20):
      k=random.randint(1,n-1);t=random.randint(0,k);x=arb(A,t,k-t)
      if x<w-1e-9:w=x;print("arb hill",n,t,k-t,x,flush=True)
