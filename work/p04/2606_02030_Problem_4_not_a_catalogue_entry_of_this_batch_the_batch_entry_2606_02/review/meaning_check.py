"""Literal check of the statement on all graphs with at most 7 vertices (networkx atlas).
DOM(L(G)) >= k iff E(G) has a k-colouring in which every closed neighbourhood of L(G)
meets every colour. Tests k = min degree of G (Problem 4), and also
k = ceil(mindeg L(G) / 2) + 1 (the consequence mentioned in the paper), and counts the
graphs with an edge for which mindeg L(G) > 2*mindeg(G) - 2."""
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from pysat.solvers import Cadical153

def dom_at_least(H, k):
    vs = list(H); idx = {v: i for i, v in enumerate(vs)}
    x = lambda v, c: idx[v] * k + c + 1
    with Cadical153() as s:
        for v in vs:
            for a in range(k):
                for b in range(a):
                    s.add_clause([-x(v, a), -x(v, b)])
            for c in range(k):
                s.add_clause([x(w, c) for w in [v, *H[v]]])
        return s.solve()

n = bad4 = badT = gap = edges = tight = 0
for G in graph_atlas_g():
    n += 1
    d = min((k for _, k in G.degree()), default=0)
    if G.number_of_edges() == 0:
        assert d == 0
        continue
    edges += 1
    L = nx.line_graph(G)
    dl = min(k for _, k in L.degree())
    if d and not dom_at_least(L, d): bad4 += 1; print("P4 fails", G.edges())
    if G.number_of_edges() <= 9 and not dom_at_least(L, d + 1): tight += 1
    if not dom_at_least(L, (dl + 1) // 2 + 1): badT += 1; print("T fails", G.edges())
    if dl > 2 * d - 2: gap += 1
print(dict(graphs=n, with_edges=edges, problem4_failures=bad4, half_bound_failures=badT,
           DOM_equals_min_degree_among_at_most_9_edges=tight, mindegL_exceeds_2d_minus_2=gap))
