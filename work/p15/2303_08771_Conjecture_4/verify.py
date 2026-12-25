"""Numerical check of the construction and of the key lemma (not needed for the proof).
Greedy tree T2 on top of a Hamiltonian path P, then independent checks with networkx,
and a brute-force check that small unions of two spanning trees have no strongly woody 2-colouring."""
import itertools, random, networkx as nx

def build(L, M):
    n = M * L
    ordv = sorted(range(n), key=lambda x: (x % L, x // L))   # multiples of L first
    P = nx.path_graph(n); T = nx.Graph(); T.add_nodes_from(range(n)); G = P.copy()
    for m in range(1, n):
        v = ordv[m]
        near = nx.single_source_shortest_path_length(G, v, cutoff=L - 1)
        cand = [w for w in ordv[:m] if T.degree(w) <= 2 and w not in near]
        if not cand: return None
        w = random.choice(cand); T.add_edge(v, w); G.add_edge(v, w)
    return P, T, G

def zeta_le_2(G):
    E = [tuple(sorted(e)) for e in G.edges()]; broken = []
    for c in nx.simple_cycles(G):
        ce = [tuple(sorted((c[i], c[(i + 1) % len(c)]))) for i in range(len(c))]
        broken += [[E.index(f) for f in ce if f != e] for e in ce]
    return any(all(len({col[i] for i in b}) == 2 for b in broken)
               for col in itertools.product((0, 1), repeat=len(E)))

random.seed(1)
for L, M in ((4, 30), (6, 100), (8, 300)):
    r = build(L, M); assert r, "greedy stuck: M too small"
    P, T, G = r
    assert nx.is_tree(P) and nx.is_tree(T) and G.number_of_edges() == 2 * (len(G) - 1)
    print("L", L, "n", len(G), "girth", nx.girth(G), "max degree", max(d for _, d in G.degree()))
    assert nx.girth(G) >= L
cnt = 0
for n in (4, 5, 6, 7):
    for _ in range(200):
        P = nx.path_graph(n); T = nx.random_labeled_tree(n, seed=random.randrange(10**9))
        if any(P.has_edge(*e) for e in T.edges()): continue
        assert not zeta_le_2(nx.compose(P, T)); cnt += 1
        if cnt % 15 == 0: break
print("small unions of two edge-disjoint spanning trees, all with zeta > 2:", cnt)
# sanity: the test is able to succeed
assert zeta_le_2(nx.cycle_graph(6)) and not zeta_le_2(nx.cycle_graph(3))
