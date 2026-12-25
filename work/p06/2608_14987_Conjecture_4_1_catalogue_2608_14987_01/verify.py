"""Independent check of the theorem behind arXiv:2608.14987, Conjecture 4.1:
phi_G (set x_v = 0, keep the coefficients at G-parking monomials) is a bijection Slim_G -> Park_G.
All graphs of the networkx atlas with 2..6 vertices and at most MAXE edges (disconnected ones
included), every root v; ranks over F_p, p = 1000003.
rank(phi) mod p = #PF proves surjectivity over Q; rank(Slim) mod p = #PF is a consistency check.
"""
import itertools, sys, networkx as nx
from networkx.generators.atlas import graph_atlas_g
P = 1000003
MAXE = int(sys.argv[1]) if len(sys.argv) > 1 else 8

def rank(rows):
    piv = {}
    for v in rows:
        v = {k: c % P for k, c in v.items() if c % P}
        while v:
            k = max(v)
            if k not in piv:
                i = pow(v[k], -1, P); piv[k] = {a: b * i % P for a, b in v.items()}; break
            c = v[k]
            for a, b in piv[k].items():
                n = (v.get(a, 0) - c * b) % P
                if n: v[a] = n
                else: v.pop(a, None)
    return len(piv)

def times(p, i, j):                       # p * (x_i - x_j)
    r = {}
    for m, c in p.items():
        for k, s in ((i, 1), (j, -1)):
            q = m[:k] + (m[k] + 1,) + m[k + 1:]
            r[q] = r.get(q, 0) + s * c
    return {k: c for k, c in r.items() if c}

graphs = pairs = 0
for G in graph_atlas_g():
    n, E = G.number_of_nodes(), sorted(tuple(sorted(e)) for e in G.edges())
    if not 2 <= n <= 6 or len(E) > MAXE: continue
    prods = {(): {(0,) * n: 1}}; slim = []
    for r in range(len(E) + 1):
        for H in itertools.combinations(E, r):
            if r: prods[H] = times(prods[H[:-1]], *H[-1])
            K = nx.Graph(); K.add_nodes_from(G); K.add_edges_from(set(E) - set(H))
            if nx.is_connected(K): slim.append(prods[H])
    dim = rank(slim)
    for v in G:
        O = [u for u in G if u != v]
        cond = [[(s, sum(w not in S for w in G[s])) for s in S]
                for k in range(1, n) for S in itertools.combinations(O, k)]
        PF = set()
        for t in itertools.product(*[range(G.degree(u)) for u in O]):
            a = [0] * n
            for u, x in zip(O, t): a[u] = x
            if all(any(a[s] < d for s, d in c) for c in cond): PF.add(tuple(a))
        rk = rank([{m: c for m, c in p.items() if m in PF} for p in slim])
        assert rk == dim == len(PF), (E, v, rk, dim, len(PF))
        pairs += 1
    graphs += 1
print("graphs", graphs, "rooted pairs", pairs, "all bijective")
