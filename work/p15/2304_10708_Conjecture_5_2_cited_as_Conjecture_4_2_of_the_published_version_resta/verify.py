"""Independent numerical checks of every step of the write-up (exact integers)."""
from math import comb
def parts(n, m=None):
    if m is None: m = n
    if n == 0: yield (); return
    for a in range(min(n, m), 0, -1):
        for r in parts(n - a, a): yield (a,) + r
M = 600
p = [1] + [0]*M
for k in range(1, M+1):
    for n in range(k, M+1): p[n] += p[n-k]
s1 = [0]*(M+1); s2 = [0]*(M+1)
for d in range(1, M+1):
    for m in range(d, M+1, d): s1[m] += d; s2[m] += d*d
c = [m*s1[m] + sum(s1[a]*s1[m-a] for a in range(m+1)) + 2*s1[m] - 3*s2[m] for m in range(M+1)]
print("c(0..12) =", c[:13])
assert all(x >= 0 for x in c[5:])
assert all(s2[m] <= 2*m*m for m in range(M+1))
for n in range(0, 23):                       # from the definition of Psi
    tot = N = 0
    for l in parts(n):
        conj = [sum(1 for x in l if x > j) for j in range(n+2)]
        nl = sum(i*x for i, x in enumerate(l))
        assert nl == sum(comb(x, 2) for x in conj)
        N += nl
        tot += comb(len(l), 2) + nl + sum(conj[j]*conj[j+1] for j in range(n+1))
    assert tot == 3*N
    assert 2*N == sum((s2[m]-s1[m])*p[n-m] for m in range(1, n+1))
    assert n*(n-1)*p[n] - 2*tot == sum(c[m]*p[n-m] for m in range(1, n+1))
    if n <= 10: print(n, p[n]*comb(n, 2), tot)
for n in range(M+1):
    assert n*p[n] == sum(s1[m]*p[n-m] for m in range(1, n+1))
    if n >= 2: assert p[n] <= p[n-1] + p[n-2]
    v = sum(c[m]*p[n-m] for m in range(1, n+1))
    assert (v > 0) == (n >= 7 or False) or n in (0, 1), (n, v)
    if n >= 9: assert v >= 2*p[n-8] + 80*p[n-9]
print("all checks passed")
