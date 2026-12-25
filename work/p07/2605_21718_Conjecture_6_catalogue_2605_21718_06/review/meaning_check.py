"""Evaluate the definitions of Swarm.Statement literally (partitions, allowed parts,
truncated subtraction, gcd in Z[x]) and compare with the values printed in the paper."""
from sympy import symbols, Poly, gcd, ZZ
from functools import reduce
x = symbols('x')
def parts(n, m=None):
    m = n if m is None else m
    if n == 0: yield []; return
    for i in range(min(n, m), 0, -1):
        for r in parts(n - i, i): yield [i] + r
pow2 = lambda i: i & (i - 1) == 0
def mul(a, i):              # a * (1+x^i)
    r = a + [0] * i
    for k, c in enumerate(a): r[k + i] += c
    return r
def hs(n):
    al = [i for i in range(1, n + 1) if pow2(i)]
    out = []
    for la in parts(n):
        if not all(pow2(i) for i in la): continue
        f = [1]
        for i in al:
            assert la.count(i) <= n // i       # truncated subtraction never truncates
            for _ in range(n // i - la.count(i)): f = mul(f, i)
        out.append(f)
    return out
def unimodal(c):
    c = c + [0, 0]
    return any(all(c[i] <= c[i+1] for i in range(p)) and
               all(c[i] >= c[i+1] for i in range(p, len(c) - 1)) for p in range(len(c)))
def logc(c): return all(c[i]**2 >= c[i-1]*c[i+1] for i in range(1, len(c) - 1))
for n in range(0, 31):
    H = hs(n)
    assert len({len(f) for f in H}) == 1       # same degree
    N = [sum(t) for t in zip(*H)]
    g = reduce(gcd, [Poly(f[::-1], x, domain=ZZ) for f in H]) if n <= 14 else None
    assert g is None or g == Poly(1, x, domain=ZZ)
    assert N == N[::-1] and min(N) > 0
    print(n, len(H), 'deg', len(N) - 1, 'unimodal', unimodal(N), 'logconcave', logc(N), N if n <= 6 else '')
