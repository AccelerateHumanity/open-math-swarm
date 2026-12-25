# Independent check of the statement, straight from the definition:
# Phi_n = (x^n - 1) / prod_{d | n, d < n} Phi_d, by exact integer polynomial division.
from functools import lru_cache
def mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, c in enumerate(a):
        if c:
            for j, d in enumerate(b): r[i+j] += c*d
    return r
def div(a, b):  # b monic, exact
    a = a[:]; q = [0]*(len(a)-len(b)+1); nz = [(j, d) for j, d in enumerate(b) if d]
    for i in range(len(q)-1, -1, -1):
        c = q[i] = a[i+len(b)-1]
        if c:
            for j, d in nz: a[i+j] -= c*d
    assert not any(a)
    return q
@lru_cache(None)
def phi(n):
    f = [-1]+[0]*(n-1)+[1]
    for d in range(1, n):
        if n % d == 0: f = div(f, phi(d))
    return f
def Q01(p, q): return [0]+mul(mul(phi(q), phi(q)), phi(p*p*q))
P = [n for n in range(2, 40) if all(n % d for d in range(2, n))]
print("Q01(2,3) =", Q01(2, 3)); print("Q01(2,5) =", Q01(2, 5)); print("Q01(3,2) =", Q01(3, 2))
cnt = 0
for p in P:
    if p > 23: continue
    for q in P:
        if p == q: continue
        f = Q01(p, q); assert sum(f) == q*q and len(f) == 2 + 2*(q-1) + p*(p-1)*(q-1)
        assert (min(f) >= 0) == (p == 2 and q % 4 == 1), (p, q); cnt += 1
print("pairs p != q agreeing with the statement:", cnt)
print("excluded diagonal p = q, all coefficients >= 0:", [(p, min(Q01(p, p)) >= 0) for p in (2, 3, 5, 7)])
