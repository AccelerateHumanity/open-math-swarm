import networkx as nx,sys
sys.setrecursionlimit(9999)
N=[{1,18,35},{0,2},{0,3},{4,6},{0,5},{0,7},{8,10},{9,27},{11,36},{12,14},{13,36},{15,36},{16,36},{17,19},{0,20},{0,21},{22,24},{0,23},{0,25},{26,28},{29,36},{30,32},{31,36},{33,36},{34,36}]
G=nx.path_graph(37)
for i,s in enumerate(N):
    for v in s:G.add_edge(37+i,v)
L={}
for p in nx.all_simple_paths(G,0,36):L[len(p)]=L.get(len(p),0)+1
print(len(G),G.size(),nx.is_biconnected(G),nx.node_connectivity(G),sum(L.values()),max(L.items()),
 [v for v in range(1,36) if all(w<37 for w in G[v])], [sum(1 for w in G[e] if w>36) for e in(0,36)])
