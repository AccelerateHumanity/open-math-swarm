import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from itertools import combinations
bad=0;tight=0;n0=0
for G in graph_atlas_g():
    n=len(G)
    if n<2 or not nx.is_connected(G): continue
    n0+=1; V=list(G)
    al=max(k for k in range(1,n+1) if any(G.subgraph(S).number_of_edges()==0 for S in combinations(V,k)))
    b=max(k for k in range(1,n+1) if any(nx.is_bipartite(G.subgraph(S)) for S in combinations(V,k)))
    # leaves: literal over spanning trees
    Ls=0
    if G.number_of_edges()<=14:
        for E in combinations(G.edges,n-1):
            T=nx.Graph(E)
            if len(T)==n and nx.is_connected(T): Ls=max(Ls,sum(d==1 for _,d in T.degree))
    else:
        for k in range(1,n+1):
            if any(nx.is_connected(G.subgraph(D)) and nx.is_dominating_set(G,D) for D in combinations(V,k)): Ls=n-k;break
    s=sorted(d for _,d in G.degree)[1]
    x=Ls+b-2*al-s
    bad+=x<0; tight+=x==0
print(n0,"violations",bad,"tight",tight)
