"""Checks the two examples of writeup.md directly from the definitions (plain sets), and against the formulas."""
from itertools import combinations as C
from math import comb
from collections import Counter

def turan(m):
    """Turan's (n,4,3) system on 0..m-1, parts = residues mod 3."""
    T = []
    for t in C(range(m), 3):
        c = Counter(x % 3 for x in t)
        if len(c) == 1 or (len(c) == 2 and next((i + 1) % 3 for i in c if c[i] == 2) in c):
            T.append(t)
    return T

def complex_(n, m, T):
    return {frozenset()} | {frozenset([v]) for v in range(n)} | {frozenset(p) for p in C(range(m), 2)} | {frozenset(t) for t in T}
def check_complex(H, n):
    assert all(frozenset([v]) in H for v in range(n)) and all(X - {x} in H for X in H for x in X)
def up(H, n): return H | {I | {p} for I in H for p in range(n) if p not in I}
def alpha(H):
    c = Counter(map(len, H)); return [c[k] for k in range(max(c) + 1)]
def unimodal(a):
    return any(all(a[i] <= a[i+1] for i in range(m)) and all(a[i] >= a[i+1] for i in range(m, len(a)-1)) for m in range(len(a)))
def covered(m, T, k):
    T = [frozenset(t) for t in T]
    return sum(any(t <= frozenset(q) for t in T) for q in C(range(m), k))

if __name__ == "__main__":
    print("Example A: n=51, m=8, 28 triples")
    T8 = turan(8); assert len(T8) == 20
    T8 = T8 + [t for t in C(range(8), 3) if t not in T8][:8]
    assert len(T8) == 28 and covered(8, T8, 4) == comb(8, 4)
    H = complex_(51, 8, T8); check_complex(H, 51); U = up(H, 51)
    print(T8); print(alpha(H), unimodal(alpha(H)), alpha(U), unimodal(alpha(U)))
    print("Example B: H = K^up, m=10, 44 triples (Turan system minus one)")
    T10 = turan(10); print("Turan(10):", len(T10), "covers", covered(10, T10, 4), "of", comb(10, 4))
    best = max(T10, key=lambda t: covered(10, [x for x in T10 if x != t], 4))
    T = [x for x in T10 if x != best]; q, r = covered(10, T, 4), covered(10, T, 5)
    print("removed", best, "q,r =", q, r)
    def form(N):
        n = N + 10; t = len(T)
        a = [1, n, comb(n, 2), 120 + 45*N, q + t*N]
        b = [1, n, comb(n, 2), comb(n, 3), 45*comb(N, 2) + 120*N + 210, t*comb(N, 2) + q*N + r]
        return a, b
    good = [N for N in range(2, 1000) if unimodal(form(N)[0]) and not unimodal(form(N)[1])]
    print("good N:", good[0], "...", good[-1], len(good), form(good[0]))
    N = good[0]; n = N + 10
    K = complex_(n, 10, T); check_complex(K, n); H = up(K, n); check_complex(H, n); U = up(H, n)
    print("n =", n, alpha(H), unimodal(alpha(H)), alpha(U), unimodal(alpha(U)))
    assert (alpha(H), alpha(U)) == form(N)
