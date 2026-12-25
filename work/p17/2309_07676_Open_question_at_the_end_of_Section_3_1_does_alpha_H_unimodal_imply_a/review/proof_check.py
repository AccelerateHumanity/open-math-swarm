"""Independent check of both examples. Triple systems are parsed from solution.lean.
Faces are explicit bitmasks; the up operator is applied literally; no closed formulas."""
import re, os
from itertools import combinations
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'solution.lean')).read()
def triples(name):
    body = src.split('def %s : ' % name)[1].split(':=')[1].split('}}')[0]
    L = [tuple(map(int, t)) for t in re.findall(r'\{(\d+), (\d+), (\d+)', body)]
    assert all(a < b < c for a, b, c in L) and len(set(L)) == len(L)
    return L
def build(m, N, T):
    F = {0} | {1 << i for i in range(m + N)}
    F |= {1 << a | 1 << b for a, b in combinations(range(m), 2)}
    F |= {1 << a | 1 << b | 1 << c for a, b, c in T}
    return F
def is_complex(F, n):
    ok = 0 in F and all(1 << i in F for i in range(n))
    for X in F:
        Y = X
        while Y:
            p = Y & -Y; Y ^= p
            if X ^ p not in F: return False
    return ok
def up(F, n):
    pts = [1 << i for i in range(n)]
    return F | {I | p for I in F for p in pts if not I & p}
def count(F):
    c = [0] * 8
    for X in F: c[bin(X).count('1')] += 1
    while c[-1] == 0: c.pop()
    return c
def unimodal(c):
    c = c + [0]
    return any(all(c[i] <= c[i+1] for i in range(m)) and all(c[i] >= c[i+1] for i in range(m, len(c)-1)) for m in range(len(c)))
def cov(m, T, k):
    return sum(any(set(t) <= set(Q) for t in T) for Q in combinations(range(m), k))
T8, T10 = triples('T8'), triples('T10')
print('T8', len(T8), 'covered 4-sets', cov(8, T8, 4))
print('T10', len(T10), 'covered 4-sets', cov(10, T10, 4), '5-sets', cov(10, T10, 5))
def show(name, F, n): print(name, 'complex', is_complex(F, n), count(F), 'unimodal', unimodal(count(F)))
H = build(8, 43, T8); show('H51', H, 51); show('H51^up', up(H, 51), 51)
K = build(10, 112, T10); show('K122', K, 122); H = up(K, 122); show('K122^up', H, 122)
H2 = up(H, 122); show('K122^up^up', H2, 122)
def turan(m): return {t for t in combinations(range(m), 3)
    if (r := sorted(x % 3 for x in t)) and (r[0] == r[2] or any(sum(x % 3 == i for x in t) == 2 and sum(x % 3 == (i+1) % 3 for x in t) == 1 for i in range(3)))}
A, B = turan(8), turan(10)
print('Turan sizes', len(A), len(B), 'T8 contains Turan(8):', A <= set(T8), 'Turan(10) minus T10:', B - set(T10), set(T10) - B)
# N ranges from the write-up, by the counting formulas
from math import comb as C
t, q, r = len(T10), cov(10, T10, 4), cov(10, T10, 5); good = []
for N in range(1, 1000):
    a = [1, 10+N, C(10+N, 2), C(10, 3)+45*N, q+t*N]
    b = [1, 10+N, C(10+N, 2), C(10+N, 3), 45*C(N, 2)+120*N+210, t*C(N, 2)+q*N+r]
    if unimodal(a) and not unimodal(b): good.append(N)
print('Example B works for N in', good[0], good[-1], len(good))
