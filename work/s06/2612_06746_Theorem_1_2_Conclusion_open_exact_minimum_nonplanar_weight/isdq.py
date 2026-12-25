# Eigen-subcodes of C_{11,3} under cyclic subgroups of AGL(3,11); randomized
# information-set search (p<=2) for light nonplanar words. Any hit is re-verified
# independently (membership via parity check, weight, nonplanarity).
import numpy as np, random, sys, time
from gf import *
import os; q = int(os.environ.get("Q", "11")); THR = 2*q*(q-4)
PTS = points(q); IDX = {p: i for i, p in enumerate(PTS)}
H = parity(q); Parr = np.array(PTS)
def apply(A, b):
    Q = (Parr @ A.T + b) % q
    return (Q[:, 0] * q + Q[:, 1]) * q + Q[:, 2]
def orbits(perm, lam):
    n = len(perm); seen = np.zeros(n, bool); cols = []
    for i in range(n):
        if seen[i]: continue
        orb = []; j = i
        while not seen[j]:
            seen[j] = True; orb.append(j); j = perm[j]
        if pow(lam, len(orb), q) != 1: continue
        cols.append(orb)
    return cols
def subcode(perm, lam):
    orbs = orbits(perm, lam)
    n = len(PTS)
    M = np.zeros((n, len(orbs)), dtype=np.int64)
    for c, orb in enumerate(orbs):
        v = 1
        for j in orb:
            M[j, c] = v; v = v * lam % q
    K = nullspace_mod(H @ M % q, q)
    return K, M, np.array([len(o) for o in orbs])
def verify(word):
    assert not (H @ word % q).any()
    sp = Parr[np.nonzero(word)[0]]
    return int((word != 0).sum()), not is_planar(sp, q)
def isd(K, M, wts, iters, tag, thresh=None):
    k, n = K.shape
    if thresh is None: thresh = THR + q
    best = 10**9; found = {}
    inv = [0] + [pow(a, q - 2, q) for a in range(1, q)]
    for it in range(iters):
        perm = np.random.permutation(n)
        A = K[:, perm].copy()
        # row reduce
        r = 0; piv = []
        for c in range(n):
            if r == k: break
            nz = np.nonzero(A[r:, c])[0]
            if len(nz) == 0: continue
            i = r + nz[0]; A[[r, i]] = A[[i, r]]
            A[r] = A[r] * inv[A[r, c]] % q
            col = A[:, c].copy(); col[r] = 0
            nzr = np.nonzero(col)[0]
            if len(nzr): A[nzr] = (A[nzr] - np.outer(col[nzr], A[r])) % q
            r += 1
        W = A[:r]
        wp = wts[perm]
        cands = [W]
        if r >= 2:
            ii, jj = np.triu_indices(r, 1)
            for s in range(1, q):
                cands.append((W[ii] + s * W[jj]) % q)
        for Cd in cands:
            ww = ((Cd != 0) * wp).sum(1)
            for t in np.nonzero(ww < thresh)[0]:
                vec = np.zeros(n, dtype=np.int64); vec[perm] = Cd[t]
                word = M @ vec % q
                w, nonpl = verify(word)
                key = (w, nonpl)
                found[key] = found.get(key, 0) + 1
                if nonpl and w < THR:
                    print("!!! NONPLANAR", tag, w, flush=True)
                    np.save("hit_%s_%d.npy" % (tag.replace(' ', '_'), w), word)
            if len(ww): best = min(best, int(ww.min()))
    return best, found
if __name__ == "__main__":
    seed = int(sys.argv[1]); ntr = int(sys.argv[2]); iters = int(sys.argv[3])
    random.seed(seed); np.random.seed(seed)
    t0 = time.time()
    for trial in range(ntr):
        while True:
            A = np.array([[random.randrange(q) for _ in range(3)] for _ in range(3)])
            if rank_mod(A, q) == 3: break
        b = np.array([random.randrange(q) for _ in range(3)])
        perm = apply(A, b)
        # order
        o = 1; pk = perm.copy()
        while not (pk == np.arange(len(perm))).all():
            pk = perm[pk]; o += 1
        for oo in sorted({d for d in range(2, o + 1) if o % d == 0}):
            if oo < 2 or oo > 60: continue
            g = np.arange(len(perm))
            for _ in range(o // oo): g = perm[g]
            for lam in range(1, q):
                if pow(lam, oo, q) != 1: continue
                K, M, wts = subcode(g, lam)
                if len(K) == 0 or len(K) > 60: continue
                best, found = isd(K, M, wts, iters, "s%d_t%d_o%d_l%d" % (seed, trial, oo, lam))
                print("trial", trial, "ord", oo, "lam", lam, "norb", len(wts), "dim", len(K), "best", best,
                      sorted(found.items())[:6], "%.0fs" % (time.time() - t0), flush=True)
