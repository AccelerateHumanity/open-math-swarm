# (**) : top-k eigenvalue sum of L - Y/2 <= m + k/2 + |H|(k-t)/2 , y_i=d_i off H, t on H.
import numpy as np, networkx as nx, sys, time, itertools
from networkx.generators.atlas import graph_atlas_g
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2])
def slack(A,k,H,t):
    n=len(A); d=A.sum(1); y=np.where(H,t,d)
    w=np.linalg.eigvalsh(np.diag(d-y/2)-A)
    return d.sum()/2+k/2+H.sum()*(k-t)/2-w[-k:].sum()
def natural(A,k,mode):
    d=A.sum(1); s=np.sort(d)[::-1]; t=s[k-1]
    if t>=k: return None
    H=d>k
    return slack(A,k,H,t)
mn=9; bad=0
for g in graph_atlas_g()[2:]:
    A=nx.to_numpy_array(g); n=len(A)
    for k in range(1,n):
        v=natural(A,k,0)
        if v is not None and v<mn-1e-9: mn=v; print("nat",n,k,v,sorted(A.sum(1)))
# general H, all t>=max deg off H, t<=k
stats={}
for g in graph_atlas_g()[2:209]:
    A=nx.to_numpy_array(g); n=len(A); d=A.sum(1)
    for k in range(1,n):
        for b in range(1,2**n):
            H=np.array([(b>>i)&1 for i in range(n)],bool)
            for t in range(0,k+1):
                v=slack(A,k,H,t); mo=d[~H].max() if (~H).any() else 0
                key=("t>=dL" if t>=mo else "t<dL", "r<=k" if H.sum()<=k else "r>k", "dH>=t" if d[H].min()>=t else "dH<t")
                if v<stats.get(key,(9,))[0]-1e-9: stats[key]=(v,n,k,t,H.astype(int).tolist(),d.tolist())
for a in stats.items(): print(a)
t0=time.time(); best=9
while time.time()-t0<T:
    n=rng.integers(6,15); k=rng.integers(1,n); A=np.triu(rng.random((n,n))<rng.random(),1)*1.; A=A+A.T
    cur=natural(A,k,0); 
    if cur is None: continue
    fail=0
    while fail<150:
        B=A.copy()
        for _ in range(rng.integers(1,4)):
            i,j=rng.choice(n,2,replace=False); B[i,j]=B[j,i]=1-B[i,j]
        v=natural(B,k,0)
        if v is not None and v<=cur+1e-12:
            fail=fail+1 if v>cur-1e-9 else 0; A,cur=B,v
        else: fail+=1
    if cur<best-1e-9: best=cur; print("hill",n,k,cur,sorted(A.sum(1)),flush=True)
