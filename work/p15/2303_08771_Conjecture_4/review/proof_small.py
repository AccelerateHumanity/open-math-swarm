# Exhaustive check of the counting lemma straight from the definitions, on every graph with 3..7 vertices
# (networkx atlas): arb and zeta by brute force; G is a union of two edge-disjoint spanning trees
# iff |E| = 2(n-1) and arb(G) <= 2. Claim: every such graph has zeta > 2.
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
def cycles(G):
    idx={frozenset(e):i for i,e in enumerate(G.edges())}
    out=[]
    for c in nx.simple_cycles(G):
        out.append(sum(1<<idx[frozenset((c[i],c[(i+1)%len(c)]))] for i in range(len(c))))
    return out
def two(m,sets):   # is there a 2-colouring with no set of edges monochromatic?
    for x in range(1<<max(m-1,0)):
        if all(s&x and s&~x for s in sets): return True
    return False
tot=bad=0; by={}
for G in graph_atlas_g():
    n=G.number_of_nodes(); m=G.number_of_edges()
    if n<2 or m!=2*(n-1): continue
    C=cycles(G)
    if not two(m,C): continue
    tot+=1; by[n]=by.get(n,0)+1
    B={c&~(1<<i) for c in C for i in range(m) if c>>i&1}
    if two(m,B): bad+=1
print("unions of two edge-disjoint spanning trees by n:",by,"total",tot,"with zeta<=2:",bad)
