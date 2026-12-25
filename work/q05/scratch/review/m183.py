# independent brute-force of the literal statement on all connected graphs up to 7 vertices (networkx atlas)
import networkx as nx, itertools
from networkx.generators.atlas import graph_atlas_g
from collections import Counter
sl=Counter();ex={}
for G in graph_atlas_g():
    n=len(G)
    if n<2 or not nx.is_connected(G): continue
    b=0
    for k in range(n,0,-1):
        if any(nx.is_bipartite(G.subgraph(s)) for s in itertools.combinations(G,k)): b=k;break
    if n==2: L=2
    else:
        for k in range(1,n+1):
            if any(nx.is_connected(G.subgraph(s)) and nx.is_dominating_set(G,s) for s in itertools.combinations(G,k)): L=n-k;break
    S=nx.power(G,2)
    v=max(d for _,d in S.degree())+2*nx.radius(S)
    sl[(n,L+b-v)]+=1
    ex.setdefault((n,L+b-v),sorted(G.edges()))
for k in sorted(sl):print(k,sl[k],ex[k])
