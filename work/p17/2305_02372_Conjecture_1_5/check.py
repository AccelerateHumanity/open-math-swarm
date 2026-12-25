"""Exact check of Conjecture 1.5: for every permutation (2<=k<=6) and n=k+2..k+4, dynamic programme over
interval partitions of the positive integers (first n-1 cells inside {1..N}, last cell a tail).
All optimal partitions are enumerated and tested for the first n-3 cells being {1},...,{n-3}.
Restriction: the last cell starts at most at N+1 with N=n+4."""
from fractions import Fraction as F
from itertools import permutations
from functools import lru_cache
def run(perm, n):
    k = len(perm) + 1; N = n + 4
    p = [F(0)] + list(perm) + [F(1, 2**j) for j in range(k, N + 1)]
    def err(i, j):
        m = sum(p[i:j+1]); s = sum(p[t]*t for t in range(i, j+1)); q = sum(p[t]*t*t for t in range(i, j+1))
        return q - s*s/m
    def tail(i):  # cell {i, i+1, ...}
        r = max(i, N + 1); w = F(1, 2**(r-1))         # geometric tail from r: mass w, mean r+1, variance 2
        m = w + sum(p[i:r]); s = w*(r+1) + sum(p[t]*t for t in range(i, r))
        q = w*(2+(r+1)**2) + sum(p[t]*t*t for t in range(i, r))
        return q - s*s/m
    @lru_cache(None)
    def best(i, c):  # value, set of optimal lists of cell starts
        if c == 1: return tail(i), ((i,),)
        v, S = None, ()
        for j in range(i, N + 2 - (c - 1)):
            b, T = best(j + 1, c - 1); x = err(i, j) + b; T = tuple((i,) + t for t in T)
            if v is None or x < v: v, S = x, T
            elif x == v: S += T
        return v, S
    v, S = best(1, n)
    return v == F(8, 3 * 2**n) and all(t[:n-2] == tuple(range(1, n-1)) for t in S), len(S)
tot = 0
for k in range(2, 7):
    for perm in permutations([F(1, 2**j) for j in range(1, k)]):
        for n in range(k + 2, k + 5):
            ok, c = run(perm, n); tot += 1
            assert ok and c == 2, (perm, n, c)
print("cases", tot, "all ok, exactly two optimal sets each")
