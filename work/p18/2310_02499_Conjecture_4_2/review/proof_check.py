"""Independent recheck of the proof of Conjecture 4.2 (arXiv:2310.02499).
(a) brute force: parent map is a bijection forests -> acyclic functions; avoiding (even consecutively
    avoiding) forests have empty last layer, all patterns of length 1..4, n <= 6;
(b) brute force over ALL (n+1)^n functions: layer sizes follow the chain |A_{j+1}| ~ Bin(m, |A_j|/N);
(c) block estimate and layer_count inequality with the explicit constants, exact rationals."""
from itertools import product, permutations, combinations
from fractions import Fraction as Fr
from math import comb, log, ceil
from collections import Counter

def layers(p, n, pi):
    k = len(pi); m = n // k
    A = {v for v in range(n) if v // m == pi[0]}; out = [A]
    for i in range(1, k):
        A = {v for v in range(n) if v // m == pi[i] and p[v] in A}; out.append(A)
    return out
def std(seq):
    s = sorted(seq); return tuple(s.index(x) for x in seq)
def chain(m, N, k):
    """exact counts/N^(..) : distribution of |A_k| as Fractions"""
    d = {m: Fr(1)}
    for _ in range(k - 1):
        e = Counter()
        for a, w in d.items():
            q = Fr(a, N)
            for b in range(m + 1):
                x = comb(m, b) * q**b * (1 - q)**(m - b)
                if x: e[b] += w * x
        d = e
    return d

# (a) forests from edge sets + roots, parent map by search from the roots
for n in range(1, 6):
    E = list(combinations(range(n), 2)); seen = set(); tot = 0
    for r in range(n):
        for es in combinations(E, r):
            comp = list(range(n)); ok = True
            for a, b in es:
                if comp[a] == comp[b]: ok = False; break
                x, y = comp[a], comp[b]; comp = [x if c == y else c for c in comp]
            if not ok: continue
            classes = {}
            for v in range(n): classes.setdefault(comp[v], []).append(v)
            adj = {v: [] for v in range(n)}
            for a, b in es: adj[a].append(b); adj[b].append(a)
            for roots in product(*classes.values()):
                par = [None] * n; st = list(roots); done = set(roots)
                while st:
                    v = st.pop()
                    for w in adj[v]:
                        if w not in done: done.add(w); par[w] = v; st.append(w)
                tot += 1; seen.add(tuple(par))
    assert tot == len(seen) == (n + 1)**(n - 1)
print("a1: parent map injective, counts (n+1)^(n-1), n<=5")
for n in range(1, 7):
    nonempty = 0
    pats = [pi for k in range(1, min(n, 4) + 1) for pi in permutations(range(k))]
    for p in product([None] + list(range(n)), repeat=n):
        cons = set(); ok = True
        for v in range(n):
            s = [v]
            while p[s[-1]] is not None and len(s) <= n: s.append(p[s[-1]])
            if len(s) > n: ok = False; break
            for k in range(1, min(4, len(s)) + 1): cons.add(std(s[:k][::-1]))
        if not ok: continue
        for pi in pats:
            if layers(p, n, pi)[-1]:
                nonempty += 1; assert pi in cons
    print("a2: n", n, "nonempty last layers, all contain pi consecutively:", nonempty)
# (b)
for n, pi in [(4, (0, 1)), (5, (1, 0)), (6, (0, 1)), (6, (1, 0)), (6, (1, 0, 2)), (6, (2, 0, 1))]:
    c = Counter(len(layers(p, n, pi)[-1]) for p in product([None] + list(range(n)), repeat=n))
    d = chain(n // len(pi), n + 1, len(pi))
    T = (n + 1)**n
    assert all(d.get(b, 0) * T == c.get(b, 0) for b in range(n + 1))
print("b: layer-size law exact")
# (c)
for k, mmax in [(1, 60), (2, 60), (3, 24), (4, 12)]:
    K = 2 * k; L, C, c = 2, 0, Fr(1, 2); consts = [(L, C, c)]
    for j in range(1, k):
        rho = 1 - Fr(1, 2 * L * K); t = (1 + 1 / rho) / 2; assert t * rho < 1 < t
        M = ceil(log(2) / log(t))
        while M < 5000 and t**M <= 2: M += 1
        L, C, c = M + 1, C + 1, max(c, t * rho); consts.append((L, C, c))
    print("k", k, "constants (L,C,c):", [(a, b, float(x)) for a, b, x in consts])
    for m in range(1, mmax + 1):
        for n in {k * m, k * m + k - 1}:
            assert n + 1 <= K * m
            for j, (L, C, c) in enumerate(consts):
                lhs = sum(w for b, w in chain(m, n + 1, j + 1).items() if L * b <= m)
                assert lhs <= C * c**m
    m = mmax; e = float(chain(m, k * m + 1, k).get(0, 0))
    if e: print("   P(A_k empty)^(1/n) at m =", m, ":", e**(1 / (k * m)))
print("all passed")
