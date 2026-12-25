# Monte Carlo: Var(H_n)/n^{1-2/d} for uniform points in [0,1]^d (exact min perfect matching).
import numpy as np, networkx as nx, sys
rng=np.random.default_rng(1)
def H(P):
    n=len(P); D=np.sqrt(((P[:,None,:]-P[None,:,:])**2).sum(-1))
    G=nx.Graph(); M=D.max()+1
    for i in range(n):
        for j in range(i+1,n): G.add_edge(i,j,weight=M-D[i,j])
    m=nx.max_weight_matching(G,maxcardinality=True)
    return sum(D[i,j] for i,j in m)
for n in (16,64):
  for d in (2,4,8,16,32,64):
    vals=[H(rng.random((n,d))) for _ in range(300 if n==16 else 120)]
    v=np.var(vals,ddof=1); print(n,d,round(np.mean(vals),3),round(v,4),"ratio",round(v/n**(1-2/d),4),"n/pi^2",round(n/np.pi**2,2),flush=True)
