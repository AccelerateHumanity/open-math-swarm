"""Search for robust non-universal-rigidity certificates.

Certificate for a graph G=(V,E) on the line:
  F subset of V (stays on the line), M = V - F, every x in M has <= 1 neighbour in F,
  base position p0 : V -> Q, shadows a : M -> Q, and a symmetric rational matrix Z on M
  such that
    Z_xx = (p_x - p_c)^2 - (a_x - p_c)^2         if c is the F-neighbour of x,
    Z_xx + Z_yy - 2 Z_xy = (p_x-p_y)^2 - (a_x-a_y)^2   for every edge xy inside M,
  and Z is positive definite.  Then q_f = (p_f, 0) (f in F), q_x = (a_x, z_x) (x in M),
  with Gram(z) = Z, is equivalent to p and not collinear; and the same works for all p
  near p0 (keep the free entries of Z, recompute the prescribed ones).
Usage: python3 search.py n e  (reads graphs from geng -C -d3 n e:e)
"""
import sys, json, itertools, subprocess, random
import numpy as np
from scipy.optimize import least_squares
import networkx as nx

GENG = "/root/lab/tmp/nauty/pynauty-2.8.8.1/src/nauty2_8_8/geng"


def graphs(n, e):
    out = subprocess.run([GENG, "-Cq", "-d3", str(n), f"{e}:{e}"], capture_output=True, text=True).stdout
    return [nx.from_graph6_bytes(l.encode()) for l in out.split()]


def candidate_F(G):
    n = G.number_of_nodes()
    res = []
    for mask in range(1 << n):
        F = [v for v in range(n) if mask >> v & 1]
        Fs = set(F)
        if len(F) == n:
            continue
        ok = all(sum(1 for u in G[v] if u in Fs) <= 1 for v in range(n) if v not in Fs)
        if ok:
            res.append(F)
    # prefer mid-size F first
    res.sort(key=lambda F: abs(len(F) - 3))
    return res


def setup(G, F):
    n = G.number_of_nodes()
    Fs = set(F)
    M = [v for v in range(n) if v not in Fs]
    idx = {v: i for i, v in enumerate(M)}
    att = {}
    for x in M:
        for u in G[x]:
            if u in Fs:
                att[x] = u
    Medges = [(x, y) for x, y in G.edges() if x in idx and y in idx]
    return M, idx, att, Medges


def try_F(G, F, rng, tries=6, delta=1.0):
    n = G.number_of_nodes()
    M, idx, att, Medges = setup(G, F)
    m = len(M)
    nv = n + m + m * m

    def unpack(v):
        p = v[:n]; a = v[n:n + m]; W = v[n + m:].reshape(m, m)
        return p, a, W

    def resid(v):
        p, a, W = unpack(v)
        Z = delta * np.eye(m) + W @ W.T
        r = []
        for x, c in att.items():
            i = idx[x]
            r.append(Z[i, i] - ((p[x] - p[c]) ** 2 - (a[i] - p[c]) ** 2))
        for x, y in Medges:
            i, j = idx[x], idx[y]
            r.append(Z[i, i] + Z[j, j] - 2 * Z[i, j] - ((p[x] - p[y]) ** 2 - (a[i] - a[j]) ** 2))
        return np.array(r)

    best = None
    for t in range(tries):
        v0 = np.concatenate([rng.uniform(-10, 10, n), rng.uniform(-10, 10, m), rng.normal(0, 1, m * m)])
        sol = least_squares(resid, v0, bounds=(-30 * np.ones(nv), 30 * np.ones(nv)), xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=4000)
        err = np.max(np.abs(sol.fun)) if len(sol.fun) else 0.0
        if best is None or err < best[0]:
            best = (err, sol.x)
        if err < 1e-9:
            break
    return best, (M, idx, att, Medges)


def main():
    n, e = int(sys.argv[1]), int(sys.argv[2])
    out = sys.argv[3]
    rng = np.random.default_rng(1)
    Gs = graphs(n, e)
    results = []
    for gi, G in enumerate(Gs):
        g6 = nx.to_graph6_bytes(G, header=False).decode().strip()
        found = None
        for F in candidate_F(G)[:60]:
            (err, v), (M, idx, att, Medges) = try_F(G, F, rng)
            if err < 1e-9:
                m = len(M)
                p = v[:n]; a = v[n:n + m]; W = v[n + m:].reshape(m, m)
                Z = np.eye(m) + W @ W.T
                found = dict(g6=g6, F=F, M=M, p=p.tolist(), a=a.tolist(), Z=Z.tolist())
                break
        print(gi, g6, "FOUND" if found else "none", found["F"] if found else "", flush=True)
        results.append(found if found else dict(g6=g6, F=None))
    json.dump(results, open(out, "w"))


if __name__ == "__main__":
    main()
