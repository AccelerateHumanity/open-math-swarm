# as gadgets.py, but v,w cofacial (G+vw planar), + pendant factors at w
import networkx as nx, pickle
from networkx.generators.atlas import graph_atlas_g
G={}
for g in graph_atlas_g():
    n=g.number_of_nodes()
    if n<2 or not nx.is_connected(g) or not nx.check_planarity(g)[0]: continue
    nb=[sum(1<<u for u in g[v]) for v in range(n)]
    I=[s for s in range(1<<n) if all(not(s>>v&1 and s&nb[v]) for v in range(n))]
    for v in range(n):
        for w in range(n):
            if v==w: continue
            c=[0]*4
            for s in I: c[(0 if s>>w&1 else 2)+(0 if s>>v&1 else 1)]+=1
            c=tuple(c)
            if c in G: continue
            h=g.copy(); h.add_edge(v,w)
            if nx.check_planarity(h)[0]: G[c]=(n,sorted(g.edges()),v,w)
pickle.dump(G,open('gadgets2.pkl','wb')); print(len(G))
