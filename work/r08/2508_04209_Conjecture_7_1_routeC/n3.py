"""N3: tr PL <= m + k/2 + t k/2 + 1/2 sum_{j notin T} p'_j d_j, P' = projection on {v in Im P, v|T=0}."""
import numpy as np, random, time, itertools, sys
from networkx.generators.atlas import graph_atlas_g
import networkx as nx
def slack(A,k,T,ev=None):
    n=len(A); d=A.sum(1); L=np.diag(d)-A
    w,V=np.linalg.eigh(L); V=V[:,::-1][:,:k]; s=w[::-1][:k].sum(); T=list(T); t=len(T)
    if t:
        u,sv,vt=np.linalg.svd(V[T,:]); N=vt[t:] if t<k else np.zeros((0,k))
        W=V@N.T; pp=(W**2).sum(1)
    else: pp=(V**2).sum(1)
    return d.sum()/2+k/2+t*k/2+.5*(pp*d).sum()-s
def allk(A,mode):
    d=A.sum(1);r=9;b=None;n=len(A)
    for k in range(1,n):
        T=np.where(d>k)[0] if mode==0 else np.where(d>=k)[0]
        if len(T)>=k: continue
        x=slack(A,k,T)
        if x<r:r=x;b=(k,len(T))
    return r,b
if __name__=="__main__":
  for mode in (0,1):
    w=0;c=0
    for g in graph_atlas_g()[2:]:
        A=nx.to_numpy_array(g); r,b=allk(A,mode)
        if r<-1e-9:c+=1
        if r<w-1e-9: w=r;print(mode,g.edges(),b,r)
    print("mode",mode,"fail count",c)
  # any subset T
  w=0
  for g in graph_atlas_g()[2:209]:
    A=nx.to_numpy_array(g);n=len(A)
    for k in range(1,n):
      for t in range(0,k+1):
        for T in itertools.combinations(range(n),t):
          x=slack(A,k,T)
          if x<w-1e-9:w=x;print("anyT",g.edges(),k,T,x)
  t0=time.time();best=9
  while time.time()-t0<200:
    n=random.randint(6,18);p=random.random();A=np.triu(np.random.rand(n,n)<p,1).astype(float);A=A+A.T
    f,_=allk(A,0);bad=0
    while bad<120:
        B=A.copy()
        for _ in range(random.randint(1,3)):
            i,j=random.sample(range(n),2);B[i,j]=B[j,i]=1-B[i,j]
        f2,b2=allk(B,0)
        if f2<=f:
            bad=0 if f2<f-1e-9 else bad+1;A=B;f=f2;b=b2
        else:bad+=1
    if f<best-1e-9:best=f;print("hill",f,n,b,sorted(A.sum(1).astype(int).tolist()),flush=True)
