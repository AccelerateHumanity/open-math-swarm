"""Independent run of the proof, following the Lean argument: Vizing by fan + Kempe swap (no solver),
vertex splitting, maximal independent set, missing colours put on edges to I. The result is checked
from the definition: every colour class is a nonempty dominating set of the line graph.
Graphs: all graphs with <= 7 vertices (networkx atlas), plus random ones."""
import random, networkx as nx
def vizing(H, d):
    """proper edge colouring of H with d > max degree colours"""
    c = {v: {} for v in H}                       # c[v][w] = colour
    miss = lambda x: set(range(d)) - set(c[x].values())
    stats = [0, 0]
    def setc(x, y, a): c[x][y] = a; c[y][x] = a
    def unset(x, y): del c[x][y]; del c[y][x]
    def shift(u, p, a):                          # lemma `fan`, p simple, a missing at u and p[-1]
        for i in range(len(p) - 1):
            b = c[u][p[i+1]]; assert b in miss(p[i])
            unset(u, p[i+1]); setc(u, p[i], b)
        assert a in miss(u) and a in miss(p[-1]); setc(u, p[-1], a)
    for u, v in H.edges():
        al = min(miss(u)); m = {}; p = [v]
        while True:
            x = p[-1]; com = miss(x) & miss(u)
            if com: stats[0] += 1; shift(u, p, min(com)); break
            m[x] = min(miss(x)); y = next(w for w, k in c[u].items() if k == m[x])
            if y not in p: p.append(y); continue
            j = p.index(y); assert j >= 1        # uv is uncoloured, so v is never hit
            be = m[x]; assert m[p[j-1]] == be    # two chain vertices missing be
            def comp(z):
                S = {z}; st = [z]
                while st:
                    q = st.pop()
                    for w, k in c[q].items():
                        if k in (al, be) and w not in S: S.add(w); st.append(w)
                return S
            for n in range(len(p)):              # first chain vertex missing be, not in comp of u
                if be in miss(p[n]):
                    S = comp(p[n])
                    if u not in S: break
            else: raise AssertionError("three ends in one path")
            for q in S:
                for w in c[q]:
                    if c[q][w] in (al, be): c[q][w] = al + be - c[q][w]
            stats[1] += 1; shift(u, p[:n+1], al); break
    for x in H: assert set(c[x]) == set(H[x]) and len(set(c[x].values())) == len(c[x])
    assert all(c[x][y] == c[y][x] for x in H for y in c[x])
    return c, stats
tot = [0, 0]
def run(G, line=False):
    d = min(k for _, k in G.degree())
    if line:                                     # remark: d = ceil(delta(L(G))/2) + 1 instead
        if not G.number_of_edges(): return 0
        d = (min(G.degree(u) + G.degree(v) - 2 for u, v in G.edges()) + 1)//2 + 1
    if d < 1: return 0
    F = {}
    if d == 1: F = {frozenset(e): 0 for e in G.edges()}
    else:
        I = {v for v in G if G.degree(v) < d}    # empty in the theorem itself
        assert not any(u in I and v in I for u, v in G.edges())
        for v in random.sample(list(G), len(G)):
            if v not in I and not I & set(G[v]): I.add(v)
        S = {}
        for v in G:
            if v not in I:
                N = [w for w in G[v] if w not in I]; random.shuffle(N); S[v] = set(N[:d-1])
        pt = lambda v, w: (v, None) if w in S[v] else (v, w)
        H = nx.Graph((pt(v, w), pt(w, v)) for v, w in G.edges() if v in S and w in S)
        assert all(k <= d-1 for _, k in H.degree())
        c, st = vizing(H, d); tot[0] += st[0]; tot[1] += st[1]
        for v, w in G.edges():
            if v in S and w in S: F[frozenset((v, w))] = c[pt(v, w)][pt(w, v)]
        for v in S:
            J = [w for w in G[v] if w in I]
            M = set(range(d)) - {F[frozenset((v, w))] for w in G[v] if w in S}
            assert J and len(M) <= len(J); M = list(M)
            for i, w in enumerate(J): F[frozenset((v, w))] = M[i] if i < len(M) else 0
    L = nx.line_graph(G); assert len(L) == len(F)
    cl = [{e for e in L if F[frozenset(e)] == k} for k in range(d)]
    assert all(X and nx.is_dominating_set(L, X) for X in cl) and sum(map(len, cl)) == len(L)
    return 1
random.seed(7)
a = sum(run(G) for G in nx.graph_atlas_g() if len(G))
print("graphs with <= 7 vertices and min degree >= 1:", a)
b = 0
for _ in range(1500):
    n = random.randint(8, 30); b += run(nx.gnp_random_graph(n, random.uniform(.2, 1), seed=random.randrange(10**9)))
    k = random.randint(2, 9)
    if n*k % 2 == 0 and k < n: b += run(nx.random_regular_graph(k, n, seed=random.randrange(10**9)))
for n in range(3, 31): b += run(nx.complete_graph(n)); b += run(nx.complete_bipartite_graph(n, n))
print("random, regular, complete, complete bipartite:", b)
print("edges coloured by fan shift alone / after a Kempe swap:", tot)
r = sum(run(G, True) for G in nx.graph_atlas_g() if len(G))
for _ in range(1500):
    n = random.randint(8, 25); r += run(nx.gnp_random_graph(n, random.uniform(.1, .9), seed=random.randrange(10**9)), True)
for a1 in range(1, 9):
    for b1 in range(1, 16): r += run(nx.complete_bipartite_graph(a1, b1), True)
print("remark, ceil(delta(L(G))/2)+1 classes, graphs with an edge:", r)
