"""Brute-force checks for the counterexample to arXiv:2307.14629, Conjecture 5.1.
F(s) = friendship graph (s triangles with a common vertex), 2s+1 vertices.
1. n = 7 (all graphs up to isomorphism): ex, EX, SPEX for F(3).
2. matching lemma: 2s vertices, <= 2s-2 missing edges => perfect matching (2s = 4, 6, 8).
3. spectral radii for larger n = 2s+1.
"""
import itertools, networkx as nx, numpy as np
from networkx.generators.atlas import graph_atlas_g
from networkx.algorithms.isomorphism import could_be_isomorphic

def pm(G):
    return 2*len(nx.max_weight_matching(G, maxcardinality=True)) == len(G)
def contains(G, s):           # F(s) in G: some N(u) has a matching of size s
    return any(len(nx.max_weight_matching(G.subgraph(G[u]), maxcardinality=True)) >= s for u in G)
def rho(G): return max(np.linalg.eigvalsh(nx.to_numpy_array(G)))

A = [G for G in graph_atlas_g() if len(G) == 7]
print("graphs on 7 vertices:", len(A))
free = [G for G in A if not contains(G, 3)]
ex = max(G.number_of_edges() for G in free)
EX = [G for G in free if G.number_of_edges() == ex]
r = max(map(rho, free)); SPEX = [G for G in free if rho(G) > r-1e-9]
print("n=7: ex =", ex, "(2s^2-1 = 17)", "EX:", [(round(rho(G), 4), sorted(dict(G.degree).values())) for G in EX])
print("     spex =", round(r, 4), "SPEX:", [(G.number_of_edges(), sorted(dict(G.degree).values())) for G in SPEX])

def classes(n, m):            # graphs with m edges on n vertices, one edge at a time, up to isomorphism
    level = [nx.empty_graph(n)]
    yield from level
    for _ in range(m):
        new = {}
        for G in level:
            for e in nx.non_edges(G):
                H = G.copy(); H.add_edge(*e)
                key = nx.weisfeiler_lehman_graph_hash(H, iterations=3)
                if not any(nx.is_isomorphic(H, K) for K in new.setdefault(key, [])):
                    new[key].append(H)
        level = [H for L in new.values() for H in L]
        yield from level
for n in (4, 6, 8):
    c = list(classes(n, n-2))
    print("matching lemma, 2s =", n, ":", len(c), "complements,", all(pm(nx.complement(C)) for C in c))
    star = nx.complement(nx.disjoint_union(nx.star_graph(n-1), nx.empty_graph(0)))
    print("   sharp (2s-1 missing edges at one vertex):", not pm(star))

for n in (7, 9, 11, 21, 51, 101):
    s = (n-1)//2
    C = nx.empty_graph(n); C.add_edges_from((2*i, 2*i+1) for i in range(s)); C.add_edge(0, n-1)
    E = nx.complement(C)
    P = nx.complete_graph(n-1); P.add_edge(0, n-1)
    assert not contains(E, s) and not contains(P, s) and E.number_of_edges() == 2*s*s-1
    print(n, "edge-extremal: e =", E.number_of_edges(), "rho-(n-2) =", rho(E)-(n-2),
          "| K_{n-1}+pendant: e =", P.number_of_edges(), "rho-(n-2) =", rho(P)-(n-2))
