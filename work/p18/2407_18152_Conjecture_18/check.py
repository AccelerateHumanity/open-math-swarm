"""Independent check of dim Z(f_{S_n}) = s and Z(f) = {left multiplications}, n <= 7.
Characters by Murnaghan-Nakayama; linear algebra modulo the prime 1000003 (rank mod p <= rank
over Q, and the s-dimensional space of multiplications always lies in Z(f) once it is checked)."""
from math import factorial
from collections import Counter
from functools import lru_cache
P = 1000003
def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in parts(n-k, k): yield (k,)+r
@lru_cache(None)
def chi(lam, mu):
    if not mu: return 1
    k, L = mu[0], len(lam)
    beta = [lam[i]+L-1-i for i in range(L)]
    t = 0
    for b in beta:
        if b-k >= 0 and b-k not in beta:
            sg = (-1)**sum(b-k < x < b for x in beta)
            nb = sorted([x for x in beta if x != b]+[b-k], reverse=True)
            t += sg*chi(tuple(x for x in (nb[i]-(L-1-i) for i in range(L)) if x), mu[1:])
    return t
def rank(rows):
    piv = {}
    for r in rows:
        r = {a: v % P for a, v in r.items() if v % P}
        while r:
            a = min(r)
            if a not in piv:
                i = pow(r[a], -1, P); piv[a] = {x: v*i % P for x, v in r.items()}; break
            c = r[a]
            for x, v in piv[a].items():
                w = (r.get(x, 0)-c*v) % P
                if w: r[x] = w
                else: r.pop(x, None)
    return len(piv)
for n in range(0, 8):
    p = list(parts(n)); s = len(p); N = factorial(n); z = []
    for m in p:
        q = 1
        for a, e in Counter(m).items(): q *= a**e*factorial(e)
        z.append(N//q)
    X = [[chi(l, m) for m in p] for l in p]
    g = [[[sum(z[t]*X[i][t]*X[j][t]*X[k][t] for t in range(s))//N for k in range(s)]
          for j in range(s)] for i in range(s)]
    if n == 4:
        q = Counter()
        for i in range(s):
            for j in range(s):
                for k in range(s):
                    if g[i][j][k]: q[tuple(sorted((X[i][-1], i) and i for i in (i, j, k)))] += g[i][j][k]
        print("f_S4 coefficients:", sorted(q.values()), "number of monomials", len(q))
    R = range(s)
    rows = []
    for k in R:
        for i in R:
            for j in range(i):
                r = Counter()
                for l in R:
                    r[l*s+j] += g[i][l][k]; r[l*s+i] -= g[l][j][k]
                rows.append(r)
    ok = all(sum(g[i][l][k]*g[a][j][l]-g[a][i][l]*g[l][j][k] for l in R) == 0
             for a in R for i in R for j in R for k in R)
    print(n, "s =", s, "dim Z(f) =", s*s-rank(rows), "multiplications in Z(f):", ok, flush=True)
