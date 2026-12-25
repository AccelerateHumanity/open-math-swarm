"""Paper definitions (closed-neighbourhood form N[S]=V, in G and complement) against the Lean ones,
and the classification, on small cases. Independent of ../check.py and ../solution.lean."""
from itertools import combinations, product
import networkx as nx

def parts(l):
    if not l: yield []; return
    for p in parts(l[1:]):
        yield [[l[0]]] + p
        for i in range(len(p)): yield p[:i] + [[l[0]] + p[i]] + p[i+1:]

def graphs(n):
    E = list(combinations(range(n), 2))
    for b in product((0, 1), repeat=len(E)):
        A = [[False]*n for _ in range(n)]
        for (u, v), x in zip(E, b): A[u][v] = A[v][u] = bool(x)
        yield A

def gds_paper(A, S):            # N_G[S] = V and N_Gbar[S] = V
    V = set(range(len(A)))
    N = lambda f: set(S) | {u for v in S for u in V if f(v, u)}
    return N(lambda v, u: A[v][u]) == V and N(lambda v, u: u != v and not A[v][u]) == V

def gds_lean(A, S):             # for all v not in S there is u in S with v~u; same in complement
    n = len(A)
    return all(any(A[v][u] for u in S) and any(v != u and not A[v][u] for u in S)
               for v in range(n) if v not in S)

def gcg(A, P, gds):             # GCG or None if P is not a gc-partition
    k = len(P); bad = [gds(A, set(p)) for p in P]
    if any(bad): return None
    H = nx.empty_graph(k)
    H.add_edges_from((i, j) for i, j in combinations(range(k), 2) if gds(A, set(P[i]) | set(P[j])))
    return H if all(d > 0 for _, d in H.degree()) else None

for n in range(0, 6):           # only-if direction, definitions agree, degenerate orders
    c = 0; real = []
    for A in graphs(n):
        for r in range(n+1):
            for S in combinations(range(n), r): assert gds_paper(A, set(S)) == gds_lean(A, set(S))
        found = False
        for P in parts(list(range(n))):
            H = gcg(A, P, gds_lean)
            if H is None: continue
            found = True; c += 1
            if n: assert len(H) >= 2
            if not any(nx.is_isomorphic(H, K) for K in real): real.append(H)
        assert found == (n != 1)  # Theorem 13 of the paper for n >= 2; K1 has none
    print("order", n, "gc-partitions", c, "GCG iso classes", len(real), "orders", sorted(len(H) for H in real))

for H in nx.graph_atlas_g():    # if direction, all isolate-free H on 2..6 vertices up to isomorphism
    k = len(H)
    if k < 2 or k > 6 or min(d for _, d in H.degree()) == 0: continue
    N = [(i, j) for i in range(k) for j in range(k) if not H.has_edge(i, j)]
    base = [('v', a) for a in range(k)] + [('w', p) for p in N]
    adj = lambda x, y: (x[0] == y[0] == 'v' and x != y) or (x[0] == 'v' and y[0] == 'w' and x[1] not in y[1]) \
        or (x[0] == 'w' and y[0] == 'v' and y[1] not in x[1])
    W = [(x, s) for x in base for s in (0, 1)]
    A = [[x[1] == y[1] and adj(x[0], y[0]) for y in W] for x in W]
    f = lambda x: x[1] if x[0] == 'v' else next(l for l in range(k) if l not in x[1])
    P = [[i for i, x in enumerate(W) if f(x[0]) == a] for a in range(k)]
    R = gcg(A, P, gds_paper)
    assert R is not None and set(map(frozenset, R.edges())) == set(map(frozenset, H.edges()))
print("construction ok for all isolate-free H on 2..6 vertices")
