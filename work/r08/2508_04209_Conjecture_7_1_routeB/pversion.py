# Test:  for P rank k proj (P1=0 or not), H subset, G graph:
# sum_E (a_ij-1) <= k/2 + 1/2 sum_{L} p_i d_i + k/2 sum_H p_i
import numpy as np, networkx as nx, sys, time
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2])
from networkx.generators.atlas import graph_atlas_g
def val(A,k,center):
    n=len(A); d=A.sum(1); L=np.diag(d)-A-np.diag(np.minimum(d,k))/2
    if center:
        C=np.eye(n)-1/n; L=C@L@C-1e3*np.ones((n,n))/n
    w=np.linalg.eigvalsh(L)[::-1]
    return A.sum()/2+k/2-w[:k].sum()
for center in (1,0):
    mn=9
    for g in graph_atlas_g()[1:]:
        A=nx.to_numpy_array(g); n=len(A)
        for k in range(1,n+(0 if center else 1)):
            v=val(A,k,center)
            if v<mn-1e-9: mn=v; print("atlas",center,n,k,v,sorted(g.degree(),key=lambda x:x[1]),flush=True)
    print("min",center,mn)
t=time.time(); best=9; cnt=0
while time.time()-t<T:
    n=rng.integers(4,16); k=rng.integers(1,n); H=rng.random(n)<rng.random()
    X=rng.normal(size=(n,k)); X*=np.exp(rng.normal(size=(n,1))*rng.random()*2); X-=X.mean(0); Q=np.linalg.qr(X)[0]; P=Q@Q.T; 
    if k==n: continue
    old=None; l=(~H)*1.
    for it in range(60):
        p=np.diag(P); M=p[:,None]+p[None]-2*P-1; W=M-(l*p)[:,None]/2-(l*p)[None]/2
        A=(W>0)*1.; np.fill_diagonal(A,0)
        if old is not None and (A==old).all(): break
        old=A; d=A.sum(1); S=np.diag(d-l*d/2-(1-l)*k/2)-A
        C=np.eye(n)-1/n; S=C@S@C-1e3/n
        w,V=np.linalg.eigh(S); V=V[:,-k:]; P=V@V.T
        s=A.sum()/2+k/2-w[-k:].sum()
    cnt+=1
    if s<best-1e-9: best=s; print(cnt,n,k,H.sum(),s,flush=True)
print(cnt,best)
