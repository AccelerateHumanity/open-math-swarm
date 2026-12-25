# test: sum top-k eigenvalues of D/2-A on 1-perp <= m + k/2 ?
import numpy as np, itertools, networkx as nx
from networkx.generators.atlas import graph_atlas_g
worst=9
for G in graph_atlas_g()[1:]:
    n=G.number_of_nodes()
    if n<2: continue
    A=nx.to_numpy_array(G); d=A.sum(0); m=d.sum()/2
    M=np.diag(d)/2-A
    # basis of 1-perp
    Q,_=np.linalg.qr(np.hstack([np.ones((n,1)),np.eye(n)[:,:n-1]]))
    B=Q[:,1:]
    ev=np.sort(np.linalg.eigvalsh(B.T@M@B))[::-1]
    for k in range(1,n):
        s=m+k/2-ev[:k].sum()
        if s<worst: worst=s; print(s,n,k,sorted(d)[::-1])
