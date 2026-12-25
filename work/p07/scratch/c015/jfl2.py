import numpy as np, itertools, networkx as nx
from networkx.generators.atlas import graph_atlas_g
from scipy.optimize import linprog
from jfl1h import Hstar
def hasfrac(G,a,b):
    nodes=list(G.nodes()); E=list(G.edges())
    if not nodes: return True
    if not E: return a<=0
    idx={v:i for i,v in enumerate(nodes)}
    M=np.zeros((len(nodes),len(E)))
    for j,(u,v) in enumerate(E): M[idx[u],j]=1; M[idx[v],j]=1
    A=np.vstack([M,-M]); bb=np.concatenate([b*np.ones(len(nodes)),-a*np.ones(len(nodes))])
    res=linprog(np.zeros(len(E)),A_ub=A,b_ub=bb,bounds=[(0,1)]*len(E),method='highs')
    return res.status==0
def idcrit(G,a,b,r):
    for I in itertools.combinations(G.nodes(),r):
        if any(G.has_edge(u,v) for u,v in itertools.combinations(I,2)): continue
        H=G.copy(); H.remove_nodes_from(I)
        if not hasfrac(H,a,b): return False
    return True
atlas=graph_atlas_g()
for a in range(1,3):
 for b in range(a,a+3):
  for r in range(1,4):
   for n in range(a+r+1,8):
    Hs=nx.from_numpy_array(Hstar(n,a,r)); lh=max(np.linalg.eigvalsh(nx.to_numpy_array(Hs)))
    for G in atlas:
      if G.number_of_nodes()!=n: continue
      lam=max(np.linalg.eigvalsh(nx.to_numpy_array(G))) if G.number_of_edges() else 0
      if lam<lh-1e-9: continue
      if nx.is_isomorphic(G,Hs): continue
      if not idcrit(G,a,b,r):
        print("CE a b r n",a,b,r,n,"lam",round(lam,4),"lamH",round(lh,4),"conn",nx.is_connected(G),sorted(G.edges()))
