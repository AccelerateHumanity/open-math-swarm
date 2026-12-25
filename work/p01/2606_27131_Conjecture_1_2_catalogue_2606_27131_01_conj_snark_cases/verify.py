"""Independent check of the counterexample (does not use the Lean file).
Usage: python3 verify.py ["0-1 2-3 ..."]   default: the order-25 graph."""
import itertools, sys
import networkx as nx
from pysat.solvers import Cadical153
S25 = "0-1 2-3 4-5 6-7 7-8 9-0 10-11 10-4 9-12 3-13 14-8 15-11 16-17 0-16 3-16 18-1 4-19 17-15 12-14 20-17 2-15 12-6 1-2 13-20 5-21 22-14 21-23 10-23 13-22 6-24 19-18 5-20 24-22 11-7 23-18"
E = [tuple(map(int, e.split('-'))) for e in (sys.argv[1] if len(sys.argv) > 1 else S25).split()]
def colourable(E):
    s = Cadical153(); v = lambda i, c: 3*i + c + 1
    for i in range(len(E)): s.add_clause([v(i, c) for c in range(3)])
    for i, j in itertools.combinations(range(len(E)), 2):
        if set(E[i]) & set(E[j]):
            for c in range(3): s.add_clause([-v(i, c), -v(j, c)])
    return s.solve()
G = nx.Graph(E); n = len(G)
d2 = sorted(v for v in G if G.degree(v) == 2)
print("n", n, "m", len(E), "deg2", d2, "max", max(d for _, d in G.degree), "girth", nx.girth(G))
assert nx.is_connected(G) and set(d for _, d in G.degree) == {2, 3}
assert not colourable(E) and all(colourable(E[:i] + E[i+1:]) for i in range(len(E)))
print("3-critical: True (nontrivial, since it has at least three vertices of degree 2)")
def comps_after(F):
    H = G.copy(); H.remove_edges_from(F); return list(nx.connected_components(H))
bad = 0
for k in (1, 2, 3):
    for F in itertools.combinations(E, k):
        C = comps_after(F)
        if len(C) == 1: continue
        for m in range(1, len(C)):
            for T in itertools.combinations(C, m):
                A = set().union(*T); B = set(G) - A
                b = sum((u in A) != (v in A) for u, v in E)
                if b <= 2 and len(A) > 1 and len(B) > 1: bad += 1
                if b <= 3 and len(A) > 1 and not A & set(d2): bad += 1
print("triangle:", sum(nx.triangles(G).values()) > 0, " cuts allowing a Hajos-join or Meredith-type extension:", bad)
def snark(H):
    HE = list(H.edges)
    if any(d != 3 for _, d in H.degree) or nx.girth(H) < 4 or colourable(HE) or not nx.is_connected(H): return False
    for k in (1, 2, 3):
        for F in itertools.combinations(HE, k):
            K = H.copy(); K.remove_edges_from(F)
            if sum(K.subgraph(c).number_of_edges() >= len(c) for c in nx.connected_components(K)) > 1: return False
    return True
# completions: a new vertex joined to three degree-2 vertices, the others joined in pairs
def pairings(L):
    if not L: yield []; return
    for j in range(1, len(L)):
        for P in pairings(L[1:j] + L[j+1:]): yield [(L[0], L[j])] + P
if n % 2:
    for T in itertools.combinations(d2, 3):
        for P in pairings([v for v in d2 if v not in T]):
            H = G.copy(); H.add_edges_from((n, t) for t in T); H.add_edges_from(P)
            if snark(H): print("snark of order", n+1, ": new vertex joined to", T, "and edges", P); raise SystemExit
