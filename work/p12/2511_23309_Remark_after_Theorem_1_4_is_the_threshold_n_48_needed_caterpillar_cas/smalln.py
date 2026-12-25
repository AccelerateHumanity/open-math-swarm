# n=6..11: the (floor(n/2)+1)-deck of a caterpillar differs from that of every other tree; n=6,7: from every other graph.
import networkx as nx
from itertools import combinations
from collections import Counter,defaultdict
def canon(H):
    # exact canonical form of a forest (AHU); None if H has a cycle
    if H.number_of_edges()+nx.number_connected_components(H)!=H.number_of_nodes(): return None
    def enc(T,v,p): return "("+"".join(sorted(enc(T,w,v) for w in T[v] if w!=p))+")"
    return "|".join(sorted(min(enc(H,c,None) for c in nx.center(H.subgraph(C))) for C in nx.connected_components(H)))
def cat(T):
    P=T.subgraph([v for v in T if T.degree(v)>1]); return all(d<=2 for _,d in P.degree())
for n in range(6,12):
    m=n//2+1; seen=defaultdict(list)
    for T in nx.nonisomorphic_trees(n):
        seen[frozenset(Counter(canon(T.subgraph(c)) for c in combinations(range(n),m)).items())].append(cat(T))
    print(n,m,"trees",sum(map(len,seen.values())),"decks shared by a caterpillar and another tree:",sum(len(v)>1 and any(v) for v in seen.values()),flush=True)
from networkx.generators.atlas import graph_atlas_g
def key(H): return tuple(sorted(d for _,d in H.degree())),tuple(sorted(nx.triangles(H).values())),nx.number_connected_components(H)  # complete invariant on 4 vertices
A=graph_atlas_g(); assert len({key(G) for G in A if len(G)==4})==11
for n in(5,6,7):
    m=n//2+1; seen=defaultdict(list)
    for G in A:
        if len(G)==n: seen[frozenset(Counter(key(G.subgraph(c)) for c in combinations(range(n),m)).items())].append(nx.is_tree(G) and cat(G))
    print("all graphs",n,m,"shared decks involving a caterpillar:",sum(len(v)>1 and any(v) for v in seen.values()))
