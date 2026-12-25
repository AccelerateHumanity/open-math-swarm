# Reviewer's check (PROOF part). Reads only the number list `certs` from solution.lean; everything else is recomputed.
import re, networkx as nx
from collections import Counter
from sympy.utilities.iterables import partitions
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
certs=[int(x) for x in re.findall(r'\d+',src.split('def certs : List ℕ := [')[1].split(']')[0])]
# Tree written out from the description, not from par.
E=[(i,i+1) for i in range(12)]+[(12,13),(12,14),(12,15),(15,16),(15,17)]+[(i,i+1) for i in range(17,24)]
G=nx.Graph(E)
assert set(G)==set(range(25)) and nx.is_tree(G)
deg=dict(G.degree); assert deg[12]==4 and deg[15]==3 and all(deg[v]<=2 for v in G if v not in(12,15))
H=nx.path_graph(range(1,23)); H.add_edges_from([(13,'a'),(13,'b'),(14,'c')])
assert nx.is_isomorphic(G,H)
def par(v): return 12 if v in(14,15) else 15 if v in(16,17) else v-1
assert {frozenset((v,par(v))) for v in range(1,25)}=={frozenset(e) for e in E}
types=[]
for c in certs:
    assert 0<=c<2**25 and c&1==0
    F=G.copy(); F.remove_edges_from([(v,par(v)) for v in range(1,25) if c>>v&1])
    B=[set(b) for b in nx.connected_components(F)]
    assert sorted(x for b in B for x in b)==list(range(25)) and all(nx.is_connected(G.subgraph(b)) for b in B)
    types.append(tuple(sorted(map(len,B),reverse=True)))
P={tuple(sorted(Counter(p).elements(),reverse=True)) for p in partitions(25)}
assert len(certs)==1958==len(set(types))==len(P) and set(types)==P
print("certs:",len(certs),"distinct types:",len(set(types)),"= all partitions of 25; >=3 ones:",sum(t.count(1)>=3 for t in types),"others:",sum(t.count(1)<3 for t in types))
