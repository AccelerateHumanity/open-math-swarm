# Search eigen-subcodes of C_{11,3} under cyclic subgroups of AGL(3,11) for light nonplanar words.
import numpy as np, itertools, random, sys
from gf import *
q = 11
PTS = points(q)
IDX = {p: i for i, p in enumerate(PTS)}
H = parity(q)
Parr = np.array(PTS)
def apply(A, b):
    Q = (Parr @ A.T + b) % q
    return np.array([IDX[tuple(r)] for r in Q])
def order(perm):
    n = len(perm); seen = np.zeros(n, bool); o = 1
    from math import gcd
    for i in range(n):
        if not seen[i]:
            l = 0; j = i
            while not seen[j]:
                seen[j] = True; j = perm[j]; l += 1
            o = o * l // gcd(o, l)
    return o
def eigen_subcode(perm, lam):
    """words f with f(perm[v]) = lam * f(v)."""
    n = len(perm); seen = np.zeros(n, bool); cols = []
    for i in range(n):
        if seen[i]: continue
        orb = []; j = i
        while not seen[j]:
            seen[j] = True; orb.append(j); j = perm[j]
        L = len(orb)
        if pow(lam, L, q) != 1: continue
        c = np.zeros(n, dtype=np.int64)
        v = 1
        for j in orb:
            c[j] = v; v = v * lam % q
        cols.append(c)
    if not cols: return None
    M = np.array(cols).T  # n x k
    K = nullspace_mod(H @ M % q, q)
    if len(K) == 0: return None
    return (K @ M.T) % q   # basis words in full coords
def minwt_enum(B, maxdim=7):
    d = len(B)
    if d > maxdim: return None
    best = []
    # projective enumeration: first nonzero coeff = 1
    for lead in range(d):
        rest = d - lead - 1
        coeffs = np.array(list(itertools.product(range(q), repeat=rest)), dtype=np.int64).reshape(q**rest, rest)
        for st in range(0, len(coeffs), 20000):
            C = coeffs[st:st+20000]
            W = (B[lead][None, :] + C @ B[lead+1:]) % q
            w = (W != 0).sum(1)
            for k in np.argsort(w)[:5]:
                best.append((int(w[k]), W[k]))
    best.sort(key=lambda t: t[0])
    return best
def report(B, tag):
    res = minwt_enum(B)
    if res is None: return
    out = []
    for w, word in res[:200]:
        if w >= 154: break
        sp = Parr[np.nonzero(word)[0]]
        pl = is_planar(sp, q)
        out.append((w, pl))
        if not pl:
            print("!!! NONPLANAR", tag, w, flush=True)
            np.save("found_%d.npy" % w, word)
    if res: print(tag, "dim", len(B), "minw", res[0][0], "light:", sorted(set(out))[:8], flush=True)
if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    ntr = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    for trial in range(ntr):
        while True:
            A = np.array([[random.randrange(q) for _ in range(3)] for _ in range(3)])
            if rank_mod(A, q) == 3: break
        b = np.array([random.randrange(q) for _ in range(3)]) * random.randint(0, 1)
        perm = apply(A, b)
        o = order(perm)
        # try subgroup generators g^k for divisors k so that order is moderate
        for k in range(1, o + 1):
            if o % k: continue
            oo = o // k
            if oo < 20: continue
            pk = np.arange(len(perm))
            for _ in range(k): pk = perm[pk]
            for lam in range(1, q):
                if pow(lam, oo, q) != 1: continue
                B = eigen_subcode(pk, lam)
                if B is None: continue
                if len(B) <= 7:
                    report(B, "trial%d ord%d lam%d" % (trial, oo, lam))
