# Common tools: GF(p) linear algebra, C_{q,3} parity check for prime q.
import numpy as np, itertools
def nullspace_mod(A, p):
    """Return basis (rows) of right kernel of A mod p."""
    A = A.copy() % p
    m, n = A.shape
    piv = []
    r = 0
    for c in range(n):
        if r == m: break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0: continue
        i = r + nz[0]
        A[[r, i]] = A[[i, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        col = A[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            A[nzr] = (A[nzr] - np.outer(col[nzr], A[r])) % p
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in set(piv)]
    B = np.zeros((len(free), n), dtype=np.int64)
    for k, fc in enumerate(free):
        B[k, fc] = 1
        for i, pc in enumerate(piv):
            B[k, pc] = (-A[i, fc]) % p
    return B
def points(q, m=3):
    return list(itertools.product(range(q), repeat=m))
def monos(q, deg, m=3):
    return [e for e in itertools.product(range(q), repeat=m) if sum(e) <= deg]
def evalmat(q, deg, pts, m=3):
    P = np.array(pts, dtype=np.int64)
    pw = np.array([[pow(a, k, q) if k > 0 else 1 for k in range(q)] for a in range(q)], dtype=np.int64)
    M = monos(q, deg, m)
    E = np.ones((len(M), len(pts)), dtype=np.int64)
    for i, e in enumerate(M):
        for j in range(m):
            E[i] = E[i] * pw[P[:, j], e[j]] % q
    return E
def parity(q, m=3):
    r = (m - 2) * (q - 1) + 3
    rd = m * (q - 1) - r - 1
    return evalmat(q, rd, points(q, m), m)
def generator(q, m=3):
    r = (m - 2) * (q - 1) + 3
    return evalmat(q, r, points(q, m), m)
def is_planar(supp_pts, q):
    """supp_pts: array k x 3 of points. True if contained in an affine plane."""
    P = np.array(supp_pts) % q
    if len(P) <= 3: return True
    D = (P[1:] - P[0]) % q
    # rank of D mod q <= 2 ?
    return rank_mod(D, q) <= 2
def rank_mod(A, p):
    A = A.copy() % p
    m, n = A.shape; r = 0
    for c in range(n):
        if r == m: break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0: continue
        i = r + nz[0]; A[[r, i]] = A[[i, r]]
        inv = pow(int(A[r, c]), p - 2, p); A[r] = A[r] * inv % p
        col = A[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr): A[nzr] = (A[nzr] - np.outer(col[nzr], A[r])) % p
        r += 1
    return r
