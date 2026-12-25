"""Print 'n r M[0..r-1] | A | B' for every (G, A, B) of exh.py, for counting good orders in C++."""
import itertools,networkx as nx
from networkx.generators.atlas import graph_atlas_g
from cogr import mats
from exh import is_tree
for G in graph_atlas_g():
    n=G.number_of_nodes()
    if n<2 or G.number_of_edges()!=2*n-2 or not nx.is_connected(G):continue
    E=list(G.edges());m=len(E)
    for Ai in itertools.combinations(range(m),n-1):
        if 0 not in Ai:continue
        Bi=[i for i in range(m) if i not in Ai];A=[E[i] for i in Ai];B=[E[i] for i in Bi]
        if not(is_tree(A,n) and is_tree(B,n)):continue
        cog,_=mats(A,B,n);print(n,n-1,*cog,'|',A,'|',B)
