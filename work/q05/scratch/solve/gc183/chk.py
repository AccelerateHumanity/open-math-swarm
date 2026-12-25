import networkx as nx,subprocess
def G(l,p):
    G=nx.Graph()
    for i in range(l):
        G.add_edge(i,(i+1)%l)
        for d in (0,1,p,p+1): G.add_edge(l+i,(i+d)%l)
        q=l-p; 
        # u_k ~ u_{k+p} and survivors
        G.add_edge(l+i,l+(i+p)%l)
        if l in(7,) or p*2+1==l or p*2-1==l: 
            G.add_edge(l+i,l+(i+l//2)%l)
    return nx.convert_node_labels_to_integers(G)
for l,p in((7,3),):
    g=G(l,p); print(sorted(dict(g.degree()).values()),nx.is_isomorphic(g,nx.circulant_graph(14,[1,4,6])) , [s for s in __import__('itertools').combinations(range(1,8),3) if nx.is_isomorphic(g,nx.circulant_graph(14,s))])
    print(subprocess.run(['./tight'],input=nx.to_graph6_bytes(g,header=False),capture_output=True))
    import itertools
    n=14
    b=max(len(s) for r in range(1,15) for s in itertools.combinations(range(n),r) if nx.is_bipartite(g.subgraph(s)))
    ga=min(len(s) for r in range(1,8) for s in itertools.combinations(range(n),r) if nx.is_connected(g.subgraph(s)) and nx.is_dominating_set(g,s))
    print(b,ga)
