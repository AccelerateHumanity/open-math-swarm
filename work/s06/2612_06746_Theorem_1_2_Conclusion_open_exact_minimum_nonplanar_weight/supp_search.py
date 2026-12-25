# Search C_{q,3} words supported inside a prescribed set U (shortened code), ISD p<=2,
# reporting nonplanar words lighter than 2q(q-4)+q; flags those < 2q(q-4).
import numpy as np, sys, os, time, itertools
from gf import *
q = int(os.environ.get("Q", "11")); THR = 2*q*(q-4)
PTS = points(q); Parr = np.array(PTS); H = parity(q)
inv = [0] + [pow(a, q - 2, q) for a in range(1, q)]
def two_planes(sp):
    # is support contained in union of two planes? brute force over planes through first point...
    return None
def run(Umask, iters, tag):
    U = np.nonzero(Umask)[0]
    K = nullspace_mod(H[:, U] % q, q)
    k, n = K.shape
    found = {}
    for it in range(iters):
        perm = np.random.permutation(n)
        A = K[:, perm].copy(); r = 0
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
        ii, jj = np.triu_indices(r, 1)
        for s in range(0, q):
            Cd = W if s == 0 else (W[ii] + s * W[jj]) % q
            ww = (Cd != 0).sum(1)
            for t in np.nonzero(ww < THR + q)[0]:
                word = np.zeros(len(PTS), dtype=np.int64); word[U[perm]] = Cd[t]
                assert not (H @ word % q).any()
                sp = Parr[np.nonzero(word)[0]]
                pl = is_planar(sp, q)
                key = (int(ww[t]), not pl); found[key] = found.get(key, 0) + 1
                if not pl and ww[t] < THR:
                    print("!!! NONPLANAR", tag, ww[t], flush=True)
                    np.save("supphit_%s_%d.npy" % (tag, ww[t]), word)
    print(tag, "|U|", n, "dim", k, sorted(found.items()), flush=True)
def plane(a, b, c, d):
    return ((a * Parr[:, 0] + b * Parr[:, 1] + c * Parr[:, 2] + d) % q) == 0
if __name__ == "__main__":
    np.random.seed(int(sys.argv[1])); iters = int(sys.argv[2])
    t, x, y = Parr[:, 0], Parr[:, 1], Parr[:, 2]
    cases = {
      "3planes_line": plane(1,0,0,0) | plane(0,1,0,0) | plane(1,1,0,0),
      "3planes_point": plane(1,0,0,0) | plane(0,1,0,0) | plane(0,0,1,0),
      "3planes_tri": plane(1,0,0,0) | plane(0,1,0,0) | plane(1,1,0,-1),
      "quadric_plane": ((y - t * x) % q == 0) | plane(1,0,0,0),
      "quadric_plane2": ((y - t * x) % q == 0) | plane(0,0,1,-1),
      "cone_plane": ((t*t + x*x - 3*y*y) % q == 0) | plane(1,0,0,0),
      "two_quadrics": ((y - t * x) % q == 0) | ((y - t * x - 1) % q == 0),
      "quadric_cyl": ((y - x * x) % q == 0) | ((t - x * x) % q == 0),
      "cubic_xyz": ((t * x * y - 1) % q == 0) | plane(1,0,0,0),
    }
    sel = sys.argv[3:] or list(cases)
    for name in sel:
        run(cases[name], iters, name)
