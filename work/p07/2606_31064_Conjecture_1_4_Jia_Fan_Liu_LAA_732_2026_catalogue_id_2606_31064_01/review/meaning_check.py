# Independent check: Lean's sums/joins rebuilt; diamond vs paw, Anstee criterion as printed in the paper (Thm 1.5/Cor 1.6), and an LP.
import itertools, networkx as nx, numpy as np
from scipy.optimize import linprog
def join(G,H): return nx.convert_node_labels_to_integers(nx.disjoint_union(G,H)) if 0 in(len(G),len(H)) else nx.full_join(G,H,rename=("g","h"))
def ext(r,p,q): return join(nx.empty_graph(r),join(nx.complete_graph(p),nx.disjoint_union(nx.complete_graph(q),nx.complete_graph(1))))
lam=lambda G: max(np.linalg.eigvalsh(nx.to_numpy_array(G)))
def lp(G,a,b):
    V=list(G);E=list(G.edges)
    if not V: return True
    if not E: return a<=0
    M=np.array([[v in e for e in E] for v in V],float)
    return linprog(np.zeros(len(E)),np.vstack([M,-M]),[b]*len(V)+[-a]*len(V),bounds=(0,1)).status==0
def anstee(G,a,b):
    V=list(G)
    for k in range(len(V)+1):
        for S in itertools.combinations(V,k):
            H=G.subgraph(set(V)-set(S))
            if b*k-sum(a-d for _,d in H.degree if d<a)<0: return False
    return True
def crit(G,a,b,r,f):
    return all(f(G.subgraph(set(G)-set(I)).copy(),a,b) for I in itertools.combinations(G,r) if G.subgraph(I).number_of_edges()==0)
bad=[]
for G in nx.graph_atlas_g():
    n=len(G)
    if n>6: continue
    for r in range(1,n):
        for a in range(1,n-r):
            H=ext(r,a-1,n-a-r)
            assert len(H)==n
            if lam(G)<lam(H)-1e-9 or nx.is_isomorphic(G,H): continue
            for b in range(a,n+1):
                x=crit(G,a,b,r,lp); assert x==crit(G,a,b,r,anstee)
                if not x: bad.append((a,b,r,n,round(lam(G),4),round(lam(H),4),nx.is_connected(G),sorted(d for _,d in G.degree)))
print(*bad,sep="\n")
