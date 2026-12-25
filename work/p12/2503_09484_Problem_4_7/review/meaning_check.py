# Meaning review: rebuilds the tree from the parent function in solution.lean, compares it with the
# write-up's tree, and checks each listed certificate from the definition of a connected partition.
import re, networkx as nx
from pathlib import Path
from sympy.utilities.iterables import partitions
src=(Path(__file__).resolve().parent.parent/"solution.lean").read_text()
par=lambda v: 12 if v in(14,15) else 15 if v in(16,17) else v-1
G=nx.Graph([(v,par(v)) for v in range(1,25)])
W=nx.path_graph(range(1,23)); W.add_edges_from([(13,23),(13,24),(14,25)])
print("order",len(G),"tree",nx.is_tree(G),"degrees>=3",sorted(d for _,d in G.degree if d>=3),"same as write-up",nx.is_isomorphic(G,W))
body=src.split("def certs : List ℕ := [")[1].split("]")[0]
certs=[int(x) for x in re.findall(r"\d+",body)]
types=set()
for c in certs:
    H=G.copy(); H.remove_edges_from([(v,par(v)) for v in range(1,25) if c>>v&1])
    blocks=list(nx.connected_components(H))
    assert set().union(*blocks)==set(G) and sum(map(len,blocks))==25
    assert all(nx.is_connected(G.subgraph(B)) for B in blocks)
    types.add(tuple(sorted(map(len,blocks),reverse=True)))
allp={tuple(sorted((k for k,m in p.items() for _ in range(m)),reverse=True)) for p in partitions(25)}
print("certificates",len(certs),"types",len(types),"partitions of 25",len(allp),"equal",types==allp)
