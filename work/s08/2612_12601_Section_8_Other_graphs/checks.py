#!/usr/bin/env python3
"""Small checks used in the write-up: (1) exhaustive check that C_4 x C_4 is not prime;
(2) the layout Lemma 3.1 for all graphs with s,t <= 24; (3) the two products of Lemma 6.6 of the source paper."""
from fractions import Fraction as F
from math import gcd, isqrt, exp

# (1) backtracking over all labelings of C_4 x C_4 (first label, 6, at vertex 0 by vertex-transitivity)
V = [(i, j) for i in range(4) for j in range(4)]
adj = [[V.index(((i+a) % 4, (j+b) % 4)) for a, b in ((1,0),(3,0),(0,1),(0,3))] for i, j in V]
def search(labels):
    f = [0]*16; nodes = 0
    def rec(k):
        nonlocal nodes
        nodes += 1
        if k == len(labels): return True
        x = labels[k]
        for v in ([0] if k == 0 else range(16)):
            if f[v] == 0 and all(f[w] == 0 or gcd(x, f[w]) == 1 for w in adj[v]):
                f[v] = x
                if rec(k+1): return True
                f[v] = 0
        return False
    return rec(0), nodes
print('C4xC4 has a prime labeling:', search([6, 12, 3, 9, 15, 10, 2, 4, 8, 14, 16, 5, 7, 1, 11, 13]))

# (2) layouts
def folded(t): return [2*j if j < t//2 else 2*(t-1-j)+1 for j in range(t)]
def test(s, t, wi, wj, order):
    pos = {(i, j): i + s*order[j] for i in range(s) for j in range(t)}
    N = s*t; assert sorted(pos.values()) == list(range(N))
    inv = [0]*N
    for (i, j), p in pos.items(): inv[p] = 1 if (i+j) % 2 == 0 else -1
    d, seen = 0, {0}
    for x in inv: d += x; seen.add(d)
    assert seen <= {-1, 0, 1} and d == 0, (s, t, wi, wj)
    for (i, j), p in pos.items():
        for ii, jj in ((i+1, j), (i, j+1)):
            if ii == s:
                if not wi: continue
                ii = 0
            if jj == t:
                if not wj: continue
                jj = 0
            assert (i+j+ii+jj) % 2 == 1 and abs(p - pos[ii, jj]) <= 2*s
n = 0
for s in range(2, 25):
    for t in range(4, 25, 2):
        if s <= t:                                            # columns of size s, folded cycle C_t
            test(s, t, False, True, folded(t)); n += 1
            if s % 2 == 0 and s >= 4: test(s, t, True, True, folded(t)); n += 1
        if t <= s: test(t, s, True, False, list(range(s))); n += 1   # columns = cycles C_t, path P_s
print('layout lemma checked for', n, 'graphs')

# (3)
P = [p for p in range(11, 101) if all(p % q for q in range(2, isqrt(p)+1))]
a = b = F(1)
for q in P:
    g = 1/(1 - F(1, q))**16 - 1
    a *= 1 + g/q; b *= 1 + g/isqrt(q)
print('products:', float(a), float(b), float(a)*exp(10/99) < 2.5, float(b)*exp(2.02) < 1000)

# (4) a prime labeling of P_4 x C_4 (rows cyclic)
L = [[6, 7, 12, 5], [1, 10, 11, 2], [4, 3, 8, 9], [15, 14, 13, 16]]
print('P4xC4 labeling ok:', sorted(sum(L, [])) == list(range(1, 17))
      and all(gcd(L[i][j], L[i][(j+1) % 4]) == 1 for i in range(4) for j in range(4))
      and all(gcd(L[i][j], L[i+1][j]) == 1 for i in range(3) for j in range(4)))
