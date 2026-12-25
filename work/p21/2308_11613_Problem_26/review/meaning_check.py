"""Independent check of the meaning of the Lean definitions.
(1) which small graphs with C(m+1,2) edges (m=3) have / lack a decomposition: the predicate is not vacuous;
(2) m=5, all C(5+1,2)=15-edge subgraphs of K_{4,4}: largest star + vertex-disjoint matching,
    and largest star + merely edge-disjoint matching (the reading NOT formalised)."""
from itertools import combinations
import networkx as nx
def spm(E):                       # vertex-disjoint star + matching, no isolated vertices
    d={}
    for e in E:
        for v in e: d[v]=d.get(v,0)+1
    big=[v for v in d if d[v]>1]
    if not big: return True
    return any(all(d[v]==1 for v in d if v!=c) for c in big)
def typ(E):                       # (star size, number of other edges)
    d={}
    for e in E:
        for v in e: d[v]=d.get(v,0)+1
    s=max(d.values()); return s,len(E)-s
def contained(a,b):               # star s + t edges inside star s' + t' edges
    (s,t),(S,T)=a,b
    if s<=1: return s+t<=T+1
    return s<=S and t<=T
def decomposes3(E):
    for h3 in combinations(E,3):
        if not spm(h3): continue
        r=[e for e in E if e not in h3]
        for h2 in combinations(r,2):
            if contained(typ(h2),typ(h3)): return True
    return False
from networkx.generators.atlas import graph_atlas_g
yes=no=0
for G in graph_atlas_g():
    if G.number_of_edges()==6 and all(k for _,k in G.degree()):
        if decomposes3([tuple(e) for e in G.edges()]): yes+=1
        else: no+=1; print("m=3, no decomposition:",list(G.edges()))
print("m=3, graphs on <=7 vertices, no isolated vertices: yes",yes,"no",no)
K=[(i,4+j) for i in range(4) for j in range(4)]
for x in K:
    E=[e for e in K if e!=x]
    vd=max(k for k in range(1,9) if any(spm(h) for h in combinations(E,k)))
    G=nx.Graph(E); ed=0
    for c in G:
        for k in range(len(G[c])+1):
            for L in combinations(G[c],k):
                F=G.copy(); F.remove_edges_from((c,l) for l in L)
                ed=max(ed,k+len(nx.max_weight_matching(F,maxcardinality=True)))
    print("K44 minus",x,"vertex-disjoint max",vd,"edge-disjoint max",ed,"m=5")
