# check F_{n+1} from Q_n partition: colour(t,a,b)=c(a^b). Q_4 with k=2: random search for partition
import random,networkx as nx,sys
n=4;V=range(16);random.seed(1)
def ok(G,col,k):
    for i in range(k):
        Vi=[v for v in G if col[v]==i]
        if not Vi or not nx.is_connected(G.subgraph(Vi)): return False
    for i in range(k):
        for j in range(i):
            H=nx.Graph();H.add_nodes_from(v for v in G if col[v] in(i,j));H.add_edges_from(e for e in G.edges if {col[e[0]],col[e[1]]}=={i,j})
            for C in nx.connected_components(H):
                if H.subgraph(C).number_of_edges()<len(C): return False
    return True
Q=nx.Graph((a,a^1<<i) for a in V for i in range(n))
F=nx.Graph()
for a in V:
    for b in V:
        F.add_edge((0,a,b),(1,b,a))
        for i in range(n):
            for t in(0,1):F.add_edge((t,a,b),(t,a,b^1<<i))
found=0
for m in range(1<<15):
    c=[m>>v&1 for v in V]
    if ok(Q,c,2):
        found+=1
        if found<=25: assert ok(F,{(t,a,b):c[a^b] for (t,a,b) in F},2)
print("Q4 partitions",found,"all lifted ok; F5 has",len(F))
