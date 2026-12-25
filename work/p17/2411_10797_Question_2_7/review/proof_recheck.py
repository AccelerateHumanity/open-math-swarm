"""Independent recheck (review, part PROOF).
1. PSL(3,4) as a permutation group on the 21 points of PG(2,4), closed up from transvections; orders from cycle lengths.
2. A8 from cycle types: class sizes by formula, and by enumeration of all permutations.
3. Entry-by-entry comparison of the sorted sequences.
4. The Lean table: exponent expo(t, s, sq) for every matrix in SL(3,4): histogram, A^e scalar, e equals the order mod scalars.
"""
from itertools import product, permutations
from collections import Counter
from math import lcm, factorial, prod
# F4 through logarithms: 1 = g^0, 2 = g, 3 = g^2 = g + 1
LOG = {1: 0, 2: 1, 3: 2}; EXP = [1, 2, 3]
mul = lambda a, b: 0 if a == 0 or b == 0 else EXP[(LOG[a] + LOG[b]) % 3]
MU = [[mul(a, b) for b in range(4)] for a in range(4)]
assert all(MU[a][b ^ c] == MU[a][b] ^ MU[a][c] for a in range(4) for b in range(4) for c in range(4))
def perm_orders(perms):
    C = Counter()
    for p in perms:
        seen = set(); l = 1
        for x in range(len(p)):
            n = 0
            while x not in seen: seen.add(x); x = p[x]; n += 1
            if n: l = lcm(l, n)
        C[l] += 1
    return C
# 1
norm = lambda v: next(tuple(MU[EXP[-LOG[c] % 3]][x] for x in v) for c in v if c)
pts = sorted({norm(v) for v in product(range(4), repeat=3) if any(v)}); ix = {p: i for i, p in enumerate(pts)}
gens = []
for i, j in permutations(range(3), 2):
    for c in (1, 2, 3):
        def f(v):
            w = list(v); w[i] ^= MU[c][v[j]]; return ix[norm(w)]
        gens.append(bytes(f(p) for p in pts))
e = bytes(range(21)); G = {e}; fr = [e]
while fr:
    nx = []
    for p in fr:
        for g in gens:
            q = bytes(g[x] for x in p)
            if q not in G: G.add(q); nx.append(q)
    fr = nx
L = perm_orders(G); print("points", len(pts), "PSL(3,4)", len(G), sorted(L.items()))
# 2
def parts(n, m):
    if n == 0: yield (); return
    for a in range(min(n, m), 0, -1):
        for r in parts(n - a, a): yield (a,) + r
F = Counter()
for p in parts(8, 8):
    if sum(a - 1 for a in p) % 2 == 0:
        F[lcm(*p)] += factorial(8) // (prod(p) * prod(factorial(c) for c in Counter(p).values()))
sgn = lambda p: sum(p[i] > p[j] for i in range(8) for j in range(i + 1, 8)) % 2
A = perm_orders(p for p in permutations(range(8)) if sgn(p) == 0)
assert A == F; print("A8", sum(A.values()), sorted(A.items()))
# 3
a, l = sorted(A.elements()), sorted(L.elements())
print("cumulative A8 ", [sum(x <= k for x in a) for k in range(1, 16)])
print("cumulative PSL", [sum(x <= k for x in l) for k in range(1, 16)])
print("dominates:", len(a) == len(l) and all(x >= y for x, y in zip(a, l)), "different:", a != l)
# 4
mm = lambda A, B: tuple(MU[A[3*i]][B[j]] ^ MU[A[3*i+1]][B[3+j]] ^ MU[A[3*i+2]][B[6+j]] for i in range(3) for j in range(3))
sc = lambda A: A[0] == A[4] == A[8] and not (A[1] or A[2] or A[3] or A[5] or A[6] or A[7])
H = Counter(); bad = 0
for M in product(range(4), repeat=9):
    a, b, c, d, e, f, g, h, l = M
    m = lambda x, y: MU[x][y]
    if m(g, m(b, f) ^ m(c, e)) ^ m(h, m(a, f) ^ m(c, d)) ^ m(l, m(a, e) ^ m(b, d)) != 1: continue
    t = a ^ e ^ l; s = m(a, e) ^ m(b, d) ^ m(l, a ^ e) ^ m(c, g) ^ m(f, h)
    x = 3 if t == s == 0 else 7 if t == 0 or s == 0 else (2 if sc(mm(M, M)) else 4) if s == m(t, t) else 5
    k, B = 1, M
    while not sc(B): B = mm(B, M); k += 1
    bad += not (k == x or (k == 1 and x == 2)); H[x] += 1
print("histogram", sorted(H.items()), sum(H.values()), "matrices where the exponent is not the order (scalars aside):", bad)
