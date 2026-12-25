# at local maximisers over weights: is P^{p-1} >= 0 on the support?  also best ratio vs chi_v
import numpy as np, networkx as nx, sys, time
from search import best
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time(); neg=0;cnt=0;mx={}
while time.time()-t0<T:
    n=int(rng.integers(6,16)); d=int(rng.integers(2,6)); U=rng.normal(size=(n,d)); U/=np.linalg.norm(U,axis=1)[:,None]
    G=U@U.T; s=rng.uniform(.05,.6); A=(G<=-s)*1.
    if A.sum()<10: continue
    for p in (2.2,2.5,2.8,3.5,4.5):
      for sg in (1,-1):
        v,w=best(A,p,sg,2,rng); I,J=np.nonzero(np.triu(A)); W=np.zeros((n,n)); W[I,J]=w; W+=W.T; W/=np.linalg.norm(W,2)
        l,Q=np.linalg.eigh(W); Am=(Q*np.maximum(l,0)**(p-1))@Q.T
        sup=W>1e-4; m=(Am[sup]).min(); cnt+=1
        if m<-1e-5 : neg+=1; print('NEG',n,d,round(1/s+1,3),p,sg,round(np.exp(v)+1,5),m,int(sup.sum()//2),flush=True) if neg<40 else None
        k=(p,sg); r=v+np.log(s)
        if r>mx.get(k,(-9,))[0]: mx[k]=(r,n,d,s)
print(cnt,neg); print(mx)
