"""Small simplicial-complex toolkit: faces, Betti numbers mod p, cup products mod p."""
import itertools, numpy as np

def closure(facets):
    faces = set()
    for f in facets:
        f = tuple(sorted(f))
        for k in range(1, len(f) + 1):
            for s in itertools.combinations(f, k):
                faces.add(s)
    byd = {}
    for s in faces:
        byd.setdefault(len(s) - 1, []).append(s)
    for d in byd:
        byd[d].sort()
    return byd

def maximal(facets):
    fs = sorted(set(tuple(sorted(f)) for f in facets), key=len, reverse=True)
    out = []
    for f in fs:
        sf = set(f)
        if not any(sf < set(g) for g in out):
            out.append(f)
    return out

def bd_matrix(byd, d, p):
    """matrix of boundary C_d -> C_{d-1} mod p (rows = (d-1)-faces)."""
    rows = {s: i for i, s in enumerate(byd.get(d - 1, []))}
    cols = byd.get(d, [])
    M = np.zeros((len(rows), len(cols)), dtype=np.int64)
    for j, s in enumerate(cols):
        for i in range(len(s)):
            t = s[:i] + s[i + 1:]
            M[rows[t], j] = (-1) ** i % p
    return M

def rref(M, p):
    M = M.copy() % p
    r = 0
    piv = []
    nr, nc = M.shape
    for c in range(nc):
        if r >= nr:
            break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        i = r + nz[0]
        if i != r:
            M[[r, i]] = M[[i, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        col = M[:, c].copy()
        col[r] = 0
        nzr = np.nonzero(col)[0]
        if len(nzr):
            M[nzr] = (M[nzr] - np.outer(col[nzr], M[r])) % p
        piv.append(c)
        r += 1
    return M[:r], piv

def rank(M, p):
    if M.size == 0:
        return 0
    return len(rref(M, p)[1])

def nullspace(M, p):
    """basis of kernel of M (columns) mod p, as rows."""
    nr, nc = M.shape
    if nr == 0:
        return np.eye(nc, dtype=np.int64)
    R, piv = rref(M, p)
    free = [c for c in range(nc) if c not in piv]
    B = np.zeros((len(free), nc), dtype=np.int64)
    for k, f in enumerate(free):
        B[k, f] = 1
        for i, c in enumerate(piv):
            B[k, c] = (-R[i, f]) % p
    return B

def betti(byd, p, maxd=None):
    D = max(byd)
    rk = {}
    for d in range(0, D + 2):
        if d == 0 or d > D:
            rk[d] = 0
        else:
            rk[d] = rank(bd_matrix(byd, d, p), p)
    return [len(byd.get(d, [])) - rk[d] - rk[d + 1] for d in range(D + 1)]

def cohom_basis(byd, d, p):
    """representatives of a basis of H^d mod p (as cochain vectors on byd[d])."""
    # cocycles: kernel of delta_d = transpose of boundary_{d+1}
    if d + 1 in byd:
        Z = nullspace(bd_matrix(byd, d + 1, p).T, p)
    else:
        Z = np.eye(len(byd[d]), dtype=np.int64)
    # coboundaries: image of delta_{d-1} = rows of boundary_d^T
    if d >= 1:
        Bm = bd_matrix(byd, d, p).T  # (#d faces) x (#d-1 faces)  -> image = column space
        Bimg = Bm.T  # rows span coboundaries
    else:
        Bimg = np.zeros((0, len(byd[d])), dtype=np.int64)
    base = rref(Bimg, p)[0] if Bimg.shape[0] else np.zeros((0, Z.shape[1]), dtype=np.int64)
    reps = []
    cur = base
    rk = cur.shape[0]
    for z in Z:
        T = np.vstack([cur, z[None, :]]) if cur.shape[0] else z[None, :]
        r2 = rank(T, p)
        if r2 > rk:
            reps.append(z)
            cur = T
            rk = r2
    return reps

def cup(byd, a, da, b, db, p):
    """cup product of cochains a (degree da) and b (degree db): Alexander-Whitney, ordered vertices."""
    ia = {s: i for i, s in enumerate(byd[da])}
    ib = {s: i for i, s in enumerate(byd[db])}
    out = np.zeros(len(byd.get(da + db, [])), dtype=np.int64)
    for j, s in enumerate(byd.get(da + db, [])):
        out[j] = (a[ia[s[:da + 1]]] * b[ib[s[da:]]]) % p
    return out

def homology_cycles(byd, d, p):
    """basis of H_d cycles mod p (only correct as dual pairing when top-dim or used with cocycles)."""
    Z = nullspace(bd_matrix(byd, d, p), p)
    return Z
