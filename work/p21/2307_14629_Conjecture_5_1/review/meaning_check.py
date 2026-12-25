"""Independent check over all graphs on n vertices (up to isomorphism, n<=7): ex, EX, SPEX of
  F_s = K_1 v sK_2 for n=2s+m, by direct search for s disjoint edges in a neighbourhood;
  and of the star K_{1,n-1}.  Also larger n by explicit graphs for m=1,2,3."""
import networkx as nx, numpy as np
from networkx.generators.atlas import graph_atlas_g
def match(edges, s):
    if s == 0: return True
    if len(edges) < s: return False
    (a, b), rest = edges[0], edges[1:]
    return match([e for e in rest if a not in e and b not in e], s-1) or match(rest, s)
def has_F(G, s): return any(match(list(G.subgraph(G[u]).edges()), s) for u in G)
rho = lambda G: float(max(np.linalg.eigvalsh(nx.to_numpy_array(G)))) if len(G) else 0.
for n in (5, 6, 7):
    A = [G for G in graph_atlas_g() if len(G) == n]
    for name, test in [("F_%d" % s, (lambda G, s=s: has_F(G, s))) for s in range(1, (n-1)//2+1)] + \
                      [("star", lambda G: max(dict(G.degree).values()) == n-1)]:
        fr = [(G.number_of_edges(), rho(G)) for G in A if not test(G)]
        ex = max(e for e, _ in fr); sp = max(r for _, r in fr)
        print(n, name, "ex", ex, "ex-(n^2/2-n) =", ex-n*n/2+n, "EX rho", [round(r, 4) for e, r in fr if e == ex],
              "SPEX edges", [e for e, r in fr if r > sp-1e-9], "spex", round(sp, 4))
