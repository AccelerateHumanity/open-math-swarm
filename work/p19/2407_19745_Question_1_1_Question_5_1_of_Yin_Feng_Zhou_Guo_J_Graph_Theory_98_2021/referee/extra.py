from itertools import permutations,product
import networkx as nx
# star graph: closed reduced walks of length 6 starting s_1 s_2 (letters <=5 suffice: each letter must occur twice)
def ap(w,n):
    p=list(range(n))
    for i in w: p[0],p[i]=p[i],p[0]
    return p
for L in (4,6):
    print(L,[w for w in product(range(1,6),repeat=L) if w[0]==1 and w[1]==2 and all(w[i]!=w[(i+1)%L] for i in range(L)) and ap(w,6)==list(range(6))])
# (4,3,2)
V=list(permutations(range(4),3)); d=lambda a,b:sum(x!=y for x,y in zip(a,b))
G=nx.Graph([(a,b) for a in V for b in V if a<b and d(a,b)==2]); C=nx.complement(G)
print('valency',G.degree(V[0]),'complement components',[len(c) for c in nx.connected_components(C)],'bip',nx.is_bipartite(G))
from collections import Counter
print(Counter((d(V[0],y),G.has_edge(V[0],y),len(set(G[V[0]])&set(G[y]))) for y in V[1:]))
for lam in range(0,10):
    for e in (True,False):
        H=nx.Graph(); H.add_nodes_from(V)
        H.add_edges_from((a,b) for a in V for b in V if a<b and G.has_edge(a,b)==e and len(set(G[a])&set(G[b]))==lam)
        if H.number_of_edges(): print('relation common',lam,'adj',e,'components',[len(c) for c in nx.connected_components(H)],'deg',H.degree(V[0]),'bip',nx.is_bipartite(H))
