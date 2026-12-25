"""Independent check for Lin-Pierson, arXiv:2511.08665, Question 4.3.6.

Homomorphisms G -> H are counted by occupancy vectors (generating polynomials
in one variable per vertex of H, exact integers). Ranks are taken mod P, which
gives a lower bound for the rank over Q.
 exact   : every H has exactly n vertices, G = K2 + K_{3,n-5} (n = 8, 9)
 relaxed : H has at most n vertices, G = the listed forest (n = 8..11)
"""
import random, sys, time
from collections import defaultdict
from itertools import combinations_with_replacement
from math import factorial
P = 10**9 + 7
B = 4  # bits per vertex of H; occupancies are at most 11 < 16

def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for a in range(min(n, m), 0, -1):
        for r in parts(n - a, a): yield (a,) + r

def rand_graph(k, n, rng):
    """random looped graph with edges on k active vertices, padded to n"""
    p, q = rng.choice([.2, .4, .6, .8]), rng.choice([.1, .3, .5, .8])
    N = [set() for _ in range(n)]
    for i in range(k):
        if rng.random() < q: N[i].add(i)
        for j in range(i):
            if rng.random() < p: N[i].add(j); N[j].add(i)
    return [sorted(s) for s in N]

def mul(f, g):
    r = defaultdict(int)
    if len(f) < len(g): f, g = g, f
    for b, y in g.items():
        for a, x in f.items(): r[a + b] += x * y
    return r

def add(fs):
    r = defaultdict(int)
    for f in fs:
        for a, x in f.items(): r[a] += x
    return r

def types(f):
    r = defaultdict(int)
    for a, x in f.items():
        t = []
        while a:
            if a & 15: t.append(a & 15)
            a >>= B
        r[tuple(sorted(t, reverse=True))] += x
    return r

def forest(n, edges, N):
    A = defaultdict(list)
    for a, b in edges: A[a].append(b); A[b].append(a)
    k = len(N); seen = set()
    def F(v, par):
        seen.add(v)
        ch = [F(c, v) for c in A[v] if c != par]
        out = []
        for h in range(k):
            f = {1 << (B * h): 1}
            for c in ch: f = mul(f, add(c[j] for j in N[h]))
            out.append(f)
        return out
    comps = [add(F(v, None)) for v in range(n) if v not in seen]
    comps.sort(key=len)
    f = {0: 1}
    for c in comps: f = mul(f, c)
    return types(f)

def k2_k3m(m, N):
    k = len(N); bits = [1 << (B * h) for h in range(k)]
    triples = defaultdict(int)
    # group ordered triples by (common neighbourhood, occupancy)
    bynb = defaultdict(lambda: defaultdict(int))
    S = [frozenset(s) for s in N]
    for a in range(k):
        for b in range(k):
            for c in range(k):
                I = S[a] & S[b] & S[c]
                if I: bynb[I][bits[a] + bits[b] + bits[c]] += 1
    tot = []
    for I, t in bynb.items():
        g = {}
        for w in combinations_with_replacement(sorted(I), m):
            x = factorial(m)
            for h in set(w): x //= factorial(w.count(h))
            g[sum(bits[h] for h in w)] = x
        tot.append(mul(t, g))
    e = defaultdict(int)
    for a in range(k):
        for b in N[a]: e[bits[a] + bits[b]] += 1
    return types(mul(add(tot), e))

class Rank:
    def __init__(s): s.rows = {}
    def insert(s, v):
        v = [x % P for x in v]
        for i in range(len(v)):
            if v[i]:
                if i in s.rows:
                    c = v[i]; v = [(x - c * y) % P for x, y in zip(v, s.rows[i])]
                else:
                    c = pow(v[i], -1, P); s.rows[i] = [x * c % P for x in v]; return True
        return False

RELAXED = {8: "0-1 1-2 1-3 0-5 3-6", 9: "0-2 0-3 0-4 0-5 0-6 0-7 1-7",
 10: "0-2 1-3 0-4 2-5 1-6 0-7 2-8", 11: "1-6 1-8 1-9 2-5 3-7 3-9"}  # forests
MAXHOM = 10**8  # keep the certificate cheap to recheck by plain enumeration

def brute(n, edges, N):
    from itertools import product
    r = defaultdict(int)
    for f in product(range(len(N)), repeat=n):
        if all(f[b] in N[f[a]] for a, b in edges):
            r[tuple(sorted((f.count(h) for h in set(f)), reverse=True))] += 1
    return dict(r)

def selftest(rng):
    for _ in range(6):
        N = rand_graph(4, 4, rng)
        e = [(0, 1), (1, 2), (3, 4)]
        assert brute(6, e, N) == dict(forest(6, e, N))
        e = [(0, 1)] + [(a, b) for a in (2, 3, 4) for b in (5, 6)]
        assert brute(7, e, N) == dict(k2_k3m(2, N))
    print("self-test ok")

def run(kind, n, gedges, count, pad, tmax):
    """greedy search, l = number of active vertices of H = number of parts"""
    ps = sorted(parts(n), key=len); R = Rank(); H = []
    t0 = time.time(); rng = random.Random(1)
    for l in range(1, n + 1):
        need = sum(len(p) == l for p in ps); got = 0
        while got < need and time.time() - t0 < tmax:
            N = rand_graph(l, n if pad else l, rng)
            d = count(N)
            if sum(d.values()) <= MAXHOM and R.insert([d.get(p, 0) for p in ps]):
                got += 1; H.append(N)
    print(kind, "n =", n, "rank", len(R.rows), "of", len(ps), "%.0fs" % (time.time() - t0), flush=True)
    return dict(kind=kind, n=n, G=gedges,
                H=[[len(N), [[i, j] for i in range(len(N)) for j in N[i] if j >= i]] for N in H])

if __name__ == "__main__":
    import json
    selftest(random.Random(0)); out = []
    for n in (8, 9):
        E = [[0, 1]] + [[a, b] for a in (2, 3, 4) for b in range(5, n)]
        out.append(run("exactly n vertices", n, E, lambda N: k2_k3m(n - 5, N), True, 200))
    for n in (8, 9, 10, 11):
        E = [list(map(int, s.split("-"))) for s in RELAXED[n].split()]
        out.append(run("at most n vertices", n, E, lambda N: forest(n, E, N), False, 300))
    json.dump(out, open(sys.argv[1], "w"))
