"""Independent recomputation for the units of R(S_n), n = 0..8.
Characters come from permutation characters on Young subgroups by Gram-Schmidt (not from
Murnaghan-Nakayama, which check.py uses). A sign vector v on the classes is the character of an
element of R(S_n) iff all scalar products <v, chi> are integers; every such v is a unit (v^2 = 1),
and all units have this form. Also checks: g^k ~ g for k prime to ord(g), and the group law."""
from math import factorial, gcd, lcm
from collections import Counter
import numpy as np
def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield (); return
    for k in range(min(n, m), 0, -1):
        for r in parts(n-k, k): yield (k,)+r
def permchar(lam, mu):
    # number of ways to put the cycles mu into labelled blocks of sizes lam (fixed cosets)
    st = Counter({lam: 1})
    for c in mu:
        new = Counter()
        for s, w in st.items():
            for i, r in enumerate(s):
                if r >= c: new[s[:i]+(r-c,)+s[i+1:]] += w
        st = new
    return sum(st.values())
def powtype(mu, k):
    return tuple(sorted((c//gcd(c, k) for c in mu for _ in range(gcd(c, k))), reverse=True))
for n in range(9):
    P = list(parts(n)); N = factorial(n); r = len(P)
    size = []
    for m in P:
        q = 1
        for a, e in Counter(m).items(): q *= a**e*factorial(e)
        size.append(N//q)
    assert sum(size) == N
    for m in P:
        o = lcm(*m) if m else 1
        assert all(powtype(m, k) == m for k in range(1, o+1) if gcd(k, o) == 1)
    X = []                                   # lexicographically decreasing order, Young's rule
    for l in P:
        v = [permchar(l, m) for m in P]
        for x in X:
            s = sum(z*a*b for z, a, b in zip(size, v, x)); assert s % N == 0
            v = [a - s//N*b for a, b in zip(v, x)]
        assert sum(z*a*a for z, a in zip(size, v)) == N and v[P.index((1,)*n)] > 0
        X.append(v)
    W = np.array(X, dtype=np.int64)*np.array(size, dtype=np.int64)   # W[i] . v = N <v, chi_i>
    good = []
    for lo in range(0, 1 << r, 1 << 18):
        idx = np.arange(lo, min(lo + (1 << 18), 1 << r), dtype=np.int64)
        V = 1 - 2*((idx[:, None] >> np.arange(r)) & 1)
        for i in range(r):
            keep = (V @ W[i]) % N == 0
            V = V[keep]
        good += [tuple(int(a) for a in v) for v in V]
    sgn = tuple((-1)**(n-len(m)) for m in P); one = (1,)*r
    exp = {one, sgn, tuple(-a for a in one), tuple(-a for a in sgn)}
    assert set(good) == exp
    assert all(tuple(a*b for a, b in zip(u, v)) in exp for u in exp for v in exp)
    print(n, "classes", r, "sign vectors", 1 << r, "units", len(good), flush=True)
