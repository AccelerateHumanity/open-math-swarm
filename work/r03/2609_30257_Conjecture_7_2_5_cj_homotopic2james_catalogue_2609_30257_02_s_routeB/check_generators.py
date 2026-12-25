"""Check, for d <= 9, with R_s R_t = R_{s0t} + R_{s1t} (Section 2.4 of arXiv:2609.30257):
the products R_{0^{a1-1}} ... R_{0^{ak-1}}, a composition of d, form a Z-basis of NSym_d."""
from itertools import product
from fractions import Fraction
def mul(u, v):
    w = {}
    for s, a in u.items():
        for t, b in v.items():
            for c in "01":
                k = s + c + t
                w[k] = w.get(k, 0) + a * b
    return w
def comps(d):
    if d == 0:
        yield ()
    for a in range(1, d + 1):
        for r in comps(d - a):
            yield (a,) + r
def det(M):
    M = [[Fraction(x) for x in r] for r in M]; n = len(M); D = Fraction(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i]), None)
        if p is None: return 0
        if p != i: M[i], M[p] = M[p], M[i]; D = -D
        D *= M[i][i]
        for r in range(i + 1, n):
            if M[r][i]:
                q = M[r][i] / M[i][i]
                M[r] = [x - q * y for x, y in zip(M[r], M[i])]
    return D
for d in range(1, 10):
    basis = ["".join(p) for p in product("01", repeat=d - 1)]
    rows = []
    for c in comps(d):
        u = {"0" * (c[0] - 1): 1}
        for a in c[1:]:
            u = mul(u, {"0" * (a - 1): 1})
        rows.append([u.get(b, 0) for b in basis])
    assert len(rows) == 2 ** (d - 1)
    print(d, len(rows), det(rows))
