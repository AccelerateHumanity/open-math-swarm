"""Generic rigidity rank via random integer realisation, rank mod a prime.
rank mod p of an integer rigidity matrix is a LOWER bound for the generic rank,
so a positive rigidity answer is a certificate; a negative one is only w.h.p."""
import numpy as np, random, math

P = 1000000007

def rank_mod_p(M):
    M = M.copy() % P
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        if r == rows: break
        piv = None
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        piv = r + nz[0]
        if piv != r:
            M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), P - 2, P)
        M[r] = (M[r] * inv) % P
        col = M[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            M[nzr] = (M[nzr] - (col[nzr, None] * M[r][None, :]) % P) % P
        r += 1
    return r

def rig_rank(n, edges, d, seed=None):
    rng = random.Random(seed)
    p = [[rng.randrange(P) for _ in range(d)] for _ in range(n)]
    M = np.zeros((len(edges), d * n), dtype=np.int64)
    for i, (u, v) in enumerate(edges):
        for t in range(d):
            x = (p[u][t] - p[v][t]) % P
            M[i, d * u + t] = x
            M[i, d * v + t] = (-x) % P
    return rank_mod_p(M)

def is_rigid(n, edges, d, seed=None):
    if d == 0: return True
    if n <= d + 1:
        return len(edges) == n * (n - 1) // 2
    return rig_rank(n, edges, d, seed) == d * n - d * (d + 1) // 2

def maxwell(n, m):
    d = 0
    for dd in range(n):
        if dd * n - dd * (dd + 1) // 2 <= m: d = dd
    return d

def rig(n, edges, seed=None):
    # rigidity is monotone decreasing in d: binary search
    lo, hi = 0, n - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if is_rigid(n, edges, mid, seed): lo = mid
        else: hi = mid - 1
    return lo

def complement_edges(n, F):
    S = set(frozenset(e) for e in F)
    return [(u, v) for u in range(n) for v in range(u + 1, n) if frozenset((u, v)) not in S]

def cycles_graph(lengths):
    F = []; n = 0
    for L in lengths:
        for i in range(L):
            F.append((n + i, n + (i + 1) % L))
        n += L
    return n, F
