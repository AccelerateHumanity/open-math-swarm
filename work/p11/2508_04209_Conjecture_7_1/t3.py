# strong form: sum top-k eig of L - diag(min(d,k))/2 on 1-perp <= m + k/2
MODE=0
import numpy as np, networkx as nx, sys, time
from networkx.generators.atlas import graph_atlas_g
def slack(A,k):
    n=len(A); d=A.sum(0); m=d.sum()/2
    M=np.diag(d)/2-A if MODE==0 else np.diag(d)-A-np.diag(np.minimum(d,k))/2
    C=np.eye(n)-1.0/n
    ev=np.sort(np.linalg.eigvalsh(C@M@C))[::-1]
    # C M C has eigenvalue 0 on 1; we need top k on 1-perp: remove one zero corresponding to 1
    # compute on basis
    return m+k/2-topk(M,k)
_B={}
def topk(M,k):
    n=len(M)
    if n not in _B:
        Q,_=np.linalg.qr(np.hstack([np.ones((n,1)),np.eye(n)[:,:n-1]])); _B[n]=Q[:,1:]
    B=_B[n]; ev=np.sort(np.linalg.eigvalsh(B.T@M@B))[::-1]; return ev[:k].sum()
if sys.argv[1]=='atlas':
    worst=9
    for G in graph_atlas_g()[1:]:
        n=G.number_of_nodes()
        if n<2: continue
        A=nx.to_numpy_array(G)
        for k in range(1,n):
            s=slack(A,k)
            if s<worst-1e-9: worst=s; print(s,n,k,sorted(A.sum(0))[::-1],list(G.edges()))
    print('atlas worst',worst)
else:
    rng=np.random.default_rng(int(sys.argv[2])); T=time.time(); worst=9
    while time.time()-T<float(sys.argv[3]):
        n=int(rng.integers(4,int(sys.argv[4]))); k=int(rng.integers(1,n))
        A=np.triu((rng.random((n,n))<rng.random()),1); A=(A|A.T).astype(float)
        s=slack(A,k)
        # hill climb
        for it in range(300):
            i,j=rng.choice(n,2,replace=False); A[i,j]=A[j,i]=1-A[i,j]
            s2=slack(A,k)
            if s2<=s: s=s2
            else: A[i,j]=A[j,i]=1-A[i,j]
        if s<worst-1e-9 or s<-1e-9: worst=min(worst,s); print(s,n,k,sorted(A.sum(0))[::-1],flush=True)
    print('worst',worst)
