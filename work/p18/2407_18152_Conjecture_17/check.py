"""Independent finite check: for each n, list all sign vectors in {1,-1}^classes which are integral
combinations of irreducible characters of S_n (n <= 6). Expected 2 for n <= 1 and 4 for n >= 2."""
from math import factorial
from collections import Counter
from functools import lru_cache
from itertools import product
def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in parts(n-k, k): yield (k,)+r
@lru_cache(None)
def chi(lam, mu):  # Murnaghan-Nakayama with beta numbers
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
for n in range(0, 7):
    p = list(parts(n)); N = factorial(n); size = []
    for m in p:
        q = 1
        for a, e in Counter(m).items(): q *= a**e*factorial(e)
        size.append(N//q)
    X = [[chi(l, m) for m in p] for l in p]
    assert all(sum(z*a*b for z, a, b in zip(size, X[i], X[j])) == (N if i == j else 0)
               for i in range(len(p)) for j in range(len(p)))
    good = [v for v in product((1, -1), repeat=len(p))
            if all(sum(z*a*b for z, a, b in zip(size, v, x)) % N == 0 for x in X)]
    print(n, "classes", len(p), "units", len(good))
