"""Sanity check of the definitions in Swarm.Statement (not of the proof)."""
import itertools, random, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
V=list(itertools.product((0,1),repeat=4))
hd=lambda x,y:sum(a!=b for a,b in zip(x,y))
C=nx.Graph(); C.add_nodes_from(V)
C.add_edges_from((x,y) for x,y in itertools.combinations(V,2) if hd(x,y) in(1,4))
lam={len(set(C[x])&set(C[y])) for x,y in C.edges}
mu={len(set(C[x])&set(C[y])) for x,y in itertools.combinations(V,2) if not C.has_edge(x,y)}
print("degrees",set(dict(C.degree).values()),"lambda",lam,"mu",mu,"diam",nx.diameter(C))
# paper's wording: hypercube plus edges between opposite vertices
Q=nx.hypercube_graph(4); Q.add_edges_from((x,tuple(1-a for a in x)) for x in V)
print("equal to hypercube+antipodal:",set(map(frozenset,Q.edges))==set(map(frozenset,C.edges)))
# independent model: folded 5-cube
F=nx.Graph()
W=[frozenset(s) for r in (0,2,4) for s in itertools.combinations(range(5),r)]
F.add_nodes_from(W); F.add_edges_from((a,b) for a,b in itertools.combinations(W,2) if len(a^b)==4)
print("isomorphic to halved construction (even subsets of 5, distance 4):",nx.is_isomorphic(C,F))
H=nx.complement(C)
def infl(c):
    P=[(v,i) for v in V for i in range(c[v])]
    G=nx.Graph(); G.add_nodes_from(P)
    G.add_edges_from((p,q) for p,q in itertools.combinations(P,2) if p[0]==q[0] or H.has_edge(p[0],q[0]))
    return G
def had2_at_least(G,k):
    """exact search: k disjoint branch sets of size <=2, pairwise adjacent"""
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc
    S=[(p,) for p in G]+[tuple(e) for e in G.edges]
    s=Cadical153()
    for i,a in enumerate(S):
        for j in range(i):
            b=S[j]
            if set(a)&set(b) or not any(G.has_edge(p,q) for p in a for q in b): s.add_clause([-i-1,-j-1])
    if k==0: return True
    if k>len(S): return False
    for cl in CardEnc.atleast(list(range(1,len(S)+1)),k,encoding=1).clauses: s.add_clause(cl)
    return s.solve()
def chi(G):  # alpha<=2: n - matching number of the complement
    return len(G)-len(nx.max_weight_matching(nx.complement(G),maxcardinality=True))
random.seed(1); bad=0; T=0
tests=[{v:0 for v in V},{v:1 for v in V}]
for v0 in V[:1]: tests.append({v:3*(v==v0) for v in V})
e=next(iter(C.edges)); tests.append({v:2*(v in e) for v in V})
for _ in range(60):
    p=random.choice((.4,.6,.8)); tests.append({v:(random.randint(1,2) if random.random()<p else 0) for v in V})
for c in tests:
    G=infl(c); T+=1
    if not had2_at_least(G,chi(G)): bad+=1; print("FAIL",c)
print("inflations tested",T,"failures",bad)
