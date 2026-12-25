"""Independent recheck of the construction in solution.lean (written from the Lean text, not from verify.py).
1. structure: simple, connected, 2q-regular, first coordinate FAT with parameter p/q, for many (k,p,q);
2. chi_FAT: for each l in 2..d+2 and each integer a = alpha*d, CP-SAT decides whether a FAT l-colouring exists
   (x[v,i] boolean, one class per v, #N(v) in class i = a + (b-a) x[v,i], b = d-(l-1)a, classes nonempty);
3. controls: composite modulus, where larger l must be found."""
import networkx as nx
from ortools.sat.python import cp_model

def prime(n): return n > 1 and all(n % t for t in range(2, int(n**.5) + 1))
def build(k, p, q, P=None):
    r = q - (k - 1) * p
    if P is None:
        P = 2 * q + 2
        while not prime(P): P += 1
    S = lambda m: {z % P for z in range(-m, m + 1) if z}
    Sp, Sr = S(p), S(r); G = nx.DiGraph()
    V = [(i, x) for i in range(k) for x in range(P)]; G.add_nodes_from(V)
    for u in V:
        for v in V:
            if (v[1] - u[1]) % P in (Sr if u[0] == v[0] else Sp): G.add_edge(u, v)
    assert all(G.has_edge(v, u) and u != v for u, v in G.edges)
    return G.to_undirected(), P, r

def structure(k, p, q):
    G, P, r = build(k, p, q); d = 2 * q
    assert nx.is_connected(G) and all(e == d for _, e in G.degree)
    for v in G:
        cnt = [0] * k
        for w in G[v]: cnt[w[0]] += 1
        assert all(cnt[i] * q == ((q - (k - 1) * p) if i == v[0] else p) * d for i in range(k))

def fat(G, l, lim=120):
    d = G.degree[next(iter(G))]; out = 'no'
    for a in range(0, d + 1):
        b = d - (l - 1) * a
        if b < 0: break
        m = cp_model.CpModel(); x = {(v, i): m.NewBoolVar('') for v in G for i in range(l)}
        for v in G:
            m.AddExactlyOne(x[v, i] for i in range(l))
            for i in range(l): m.Add(sum(x[w, i] for w in G[v]) == a + (b - a) * x[v, i])
        for i in range(l): m.AddBoolOr([x[v, i] for v in G])
        m.Add(x[next(iter(G)), 0] == 1)
        s = cp_model.CpSolver(); s.parameters.num_workers = 1; s.parameters.max_time_in_seconds = lim
        t = s.Solve(m)
        if t in (cp_model.OPTIMAL, cp_model.FEASIBLE): return 'yes'
        if t != cp_model.INFEASIBLE: out = 'undecided'
    return out

n = 0
for k in range(1, 7):
    for q in range(1, 11):
        for p in ([0] if k == 1 else range(1, q + 1)):
            if (k - 1) * p <= q and (k > 1 or q == 1): structure(k, p, q); n += 1
print('structure ok for', n, 'triples', flush=True)
for t in [(1,0,1),(2,1,1),(2,1,2),(2,1,3),(2,2,3),(2,3,4),(3,1,2),(3,1,3),(3,2,5),(4,1,3),(4,1,4),(5,1,4),(6,1,5)]:
    G, P, r = build(*t); res = {l: fat(G, l) for l in range(2, 2 * t[2] + 3)}
    good = [l for l in res if res[l] == 'yes']; und = [l for l in res if res[l] == 'undecided']
    print(t, 'P', P, 'N', len(G), 'l with FAT colouring', good, 'undecided', und, flush=True)
    assert max(good, default=1) == t[0]
for t, P in [((1,0,1),6),((2,1,2),6)]:
    G, _, _ = build(*t, P=P); print('control, modulus', P, t, [l for l in range(2, 2*t[2]+3) if fat(G, l) == 'yes'])
