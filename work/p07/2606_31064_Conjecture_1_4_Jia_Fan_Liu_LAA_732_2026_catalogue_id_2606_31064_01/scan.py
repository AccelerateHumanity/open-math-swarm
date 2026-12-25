"""Every non-critical graph with given (a,b,r,n) is a spanning subgraph of I_r v M, where M has
m=n-r vertices and no fractional [a,b]-factor. So it suffices to compare lambda(I_r v M) with
lambda(I_r v H0), H0 = K_{a-1} v (K_{m-a} u K_1).  All M with m<=7 (networkx atlas), all a<=m-1,
all b (b>=m-1 is the same as b=m-1), r<=R."""
import numpy as np, networkx as nx
from networkx.generators.atlas import graph_atlas_g
R=[1,2,3,4,5,6,8,10,15,20,40,100]
def nofactor(A,a,b):            # Anstee's criterion
    m=len(A)
    for S in range(1<<m):
        out=[v for v in range(m) if not S>>v&1]
        d=A[np.ix_(out,out)].sum(1) if out else np.zeros(0)
        if b*(m-len(out))-np.maximum(a-d,0).sum()<0: return True
    return False
def lam(A,r):
    m=len(A);B=np.ones((m+r,m+r));B[:m,:m]=A;B[m:,m:]=0
    return np.linalg.eigvalsh(B)[-1]
def H0(a,m):
    A=np.ones((m,m))-np.eye(m)
    for i in range(a-1,m-1):A[m-1,i]=A[i,m-1]=0
    return A
from collections import defaultdict
gs=defaultdict(list)
for g in graph_atlas_g():
    if g.number_of_nodes()>=2: gs[len(g)].append(nx.to_numpy_array(g))
print("a b m : [(edges of M, r where lambda(I_r v M) >= lambda(I_r v H0))]")
for m in range(2,8):
    for a in range(1,m):
        H=H0(a,m);e0=H.sum()/2;HG=nx.from_numpy_array(H)
        lh={r:lam(H,r) for r in R}
        # only graphs that win for some r need the criterion
        cand=[]
        for A in gs[m]:
            w=[r for r in R if lam(A,r)>=lh[r]-1e-9]
            if w and not nx.is_isomorphic(nx.from_numpy_array(A),HG): cand.append((A,w))
        for b in range(a,max(m,a+1)):
            assert nofactor(H,a,b)
            bad=[(int(A.sum()/2),sorted(A.sum(0).astype(int).tolist()),w) for A,w in cand if nofactor(A,a,b)]
            print(a,b,m,":",bad)
