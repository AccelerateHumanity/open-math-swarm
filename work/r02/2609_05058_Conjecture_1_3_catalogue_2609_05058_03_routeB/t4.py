# Check the special-position claims behind Theorem J (second order) and Lemma H1 (first order).
# Positions: K flat in R^d at generic p, apexes s at (0, f_s); K lifted by eps*k_u in the vertical coords.
# Over F_P: rank of M0 (eps=0) must be full-3 (J) / full-2 (H1); rank at a random eps must be full.
from rig import P, rank_mod_p, rig, is_rigid
import numpy as np, random, sys
def rmat(n, edges, pos, D):
    M = np.zeros((len(edges), D*n), dtype=np.int64)
    for i,(u,v) in enumerate(edges):
        for t in range(D):
            x = (pos[u][t]-pos[v][t]) % P
            M[i, D*u+t] = x; M[i, D*v+t] = (-x) % P
    return M
rng = random.Random(int(sys.argv[1]))
def R(): return rng.randrange(P)
bad = 0; tests = 0
for it in range(int(sys.argv[2])):
    m = rng.randint(3, 10); pr = rng.random()
    K = [(u,v) for u in range(m) for v in range(u+1,m) if rng.random() < pr]
    d = rig(m, K, seed=it)
    if d >= m-1: continue
    x0 = len(K) - (d*m - d*(d+1)//2)
    for mode in ("J", "H1"):
        if mode == "J" and x0 < 3: continue
        if mode == "H1" and m < d+3: continue
        t = 3 if mode == "J" else 2          # vertical dims
        D = d + t; n = m + 3
        E = K + [(u, m+s) for u in range(m) for s in range(3)]
        p = [[R() for _ in range(d)] for _ in range(m)]
        k = [[R() for _ in range(t)] for _ in range(m)]
        if mode == "J": f = [[1 if j==s else 0 for j in range(3)] for s in range(3)]
        else: f = [[R() for _ in range(2)] for s in range(3)]
        full = D*n - D*(D+1)//2
        def pos(eps):
            return [p[u] + [(eps*k[u][j]) % P for j in range(t)] for u in range(m)] + [[0]*d + f[s] for s in range(3)]
        r0 = rank_mod_p(rmat(n, E, pos(0), D)); r1 = rank_mod_p(rmat(n, E, pos(R()), D))
        tests += 1
        exp0 = full - (3 if mode=="J" else 2)
        if r0 != exp0 or r1 != full:
            bad += 1; print("BAD", mode, m, d, x0, K, r0, exp0, r1, full, flush=True)
print("tests", tests, "bad", bad)
