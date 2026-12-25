"""Independent recheck of the key facts in the proof of Conjecture 1.7 of arXiv:2609.05058.
A: exponent inequality (all small parameters).  B: the two counting bounds, exhaustively over F_2, F_3.
C: end-to-end over F_q: build Y,Z, scale, build p0, check the certificate and the rigidity-matrix rank.
D: the implication "independent => infinitesimally rigid" for smaller m, with rank of the rigidity matrix."""
import itertools, math, random, sys
import numpy as np
import networkx as nx
random.seed(7); rng = np.random.default_rng(7)

def rref(M, q):
    M = np.array(M, dtype=np.int64) % q; piv = []; r = 0
    for c in range(M.shape[1]):
        if r == M.shape[0]: break
        nz = np.flatnonzero(M[r:, c])
        if not len(nz): continue
        i = r + nz[0]
        if i != r: M[[r, i]] = M[[i, r]]
        M[r] = M[r] * pow(int(M[r, c]), -1, q) % q
        o = M[:, c].copy(); o[r] = 0; w = np.flatnonzero(o)
        M[w] = (M[w] - np.outer(o[w], M[r])) % q
        piv.append(c); r += 1
    return M, piv
def rank(M, q): return len(rref(M, q)[1]) if min(np.shape(M)) else 0
def kernel(M, q):
    R, piv = rref(M, q); n = R.shape[1]; free = [c for c in range(n) if c not in set(piv)]
    B = np.zeros((len(free), n), dtype=np.int64)
    for k, f in enumerate(free):
        B[k, f] = 1
        for i, c in enumerate(piv): B[k, c] = -R[i, f] % q
    return B

def A():
    t = 0
    for m in range(1, 26):
        for D in range(0, (m - 1) // 4 + 1):
            for n in range(1, 61):
                if n * D >= m * m: break
                for p in range(1, n + 1):
                    e = min(2 * p * D, n * D)
                    for k in range(0, min(p, m) + 1):
                        assert (m - k) * (p - k) + m * k > e
                        assert e + n*k + (k + n - p)*(m - k) + (n - k)*m + 1 <= 2*m*n
                        t += 1
    print('A exponent inequality ok, cases', t)

def B(q, n, m, edges):
    arcs = list(edges) + [(v, u) for u, v in edges]; D = max(sum(u == x for u, _ in arcs) for x in range(n))
    vec = np.array(list(itertools.product(range(q), repeat=n)))
    Ys = [np.array(t) for t in itertools.product(vec, repeat=m)]
    byIJ = {}; cC = 0; tot = {}
    for vals in itertools.product(range(q), repeat=len(arcs)):
        C = np.zeros((n, n), dtype=np.int64)
        for a, x in zip(arcs, vals): C[a] = x
        p = rank(C, q)
        if p == 0: continue
        for I in itertools.combinations(range(n), p):
            if rank(C[list(I)], q) < p: continue
            for J in itertools.combinations(range(n), p):
                if rank(C[:, list(J)], q) == p: byIJ[I, J] = byIJ.get((I, J), 0) + 1
        if cC < 40 or random.random() < .05:   # pair count for this C
            cC += 1; cnt = {}
            for Y in Ys:
                S = Y @ C % q; k = rank(S, q)
                z = q ** ((n - k) * m)      # number of Z with S Z^T = 0, by definition of rank
                if random.random() < .002:  # verify that number directly
                    assert (sum(not (S @ v % q).any() for v in vec)) ** m == z
                for J in itertools.combinations(range(m), k):
                    if rank(S[list(J)], q) == k: cnt[J] = cnt.get(J, 0) + z
            for J, c in cnt.items():
                k = len(J); assert c <= q ** (2*m*n - (m-k)*(p-k) - m*k)
    for (I, J), c in byIJ.items():
        e = sum(u in I or v in J for u, v in arcs)
        assert c <= q ** e and e <= min(2 * len(I) * D, n * D)
    print(f'B q={q} n={n} m={m} edges={edges}: bounds ok; matrices C tested for pairs {cC}, index pairs {len(byIJ)}')

def rigid(n, F, p, q):
    d = p.shape[1]; E = [e for e in itertools.combinations(range(n), 2) if not F.has_edge(*e)]
    M = np.zeros((len(E), d * n), dtype=np.int64)
    for k, (u, v) in enumerate(E):
        M[k, d*u:d*u+d] = p[u] - p[v]; M[k, d*v:d*v+d] = p[v] - p[u]
    return rank(M, q) == d * n - d * (d + 1) // 2

def construct(n, F, m, q):
    """random Y,Z; returns None if not independent, else p0 after the scaling step, all conditions checked"""
    arcs = [a for u, v in F.edges for a in ((u, v), (v, u))]
    Y = rng.integers(0, q, (m, n)); Z = rng.integers(0, q, (m, n))
    T = lambda Y, Z: np.array([np.outer(Y[:, u], Z[:, v]).ravel() % q for u, v in arcs])
    if arcs and rank(T(Y, Z), q) < len(arcs): return None
    K = kernel(np.vstack([Y, Z]), q); lam = rng.integers(0, q, len(K)) @ K % q
    assert lam.all(); Y = Y * lam % q; Z = Z * lam % q
    assert not (Y.sum(1) % q).any() and not (Z.sum(1) % q).any()
    if arcs: assert rank(T(Y, Z), q) == len(arcs)
    K = kernel(np.vstack([Y, Z]), q); one = np.ones((1, n), dtype=np.int64)
    d = n - 1 - 2 * m; piv = rref(np.vstack([one, K]).T, q)[1]
    B = np.vstack([one, K])[piv[:d + 1]].T
    assert rank(B, q) == d + 1 and not (Y @ B % q).any() and not (Z @ B % q).any()
    return B[:, 1:]

def graphs(n, D):
    k = n // (D + 1); yield f'{k} K{D+1}', nx.disjoint_union_all([nx.complete_graph(D+1)] * k + [nx.empty_graph(n - k*(D+1))])
    k = n // (2*D); yield f'{k} K{D},{D}', nx.disjoint_union_all([nx.complete_bipartite_graph(D, D)] * k + [nx.empty_graph(n - 2*k*D)])
    if n * D % 2 == 0: yield 'random regular', nx.random_regular_graph(D, n, seed=n + D)

if __name__ == '__main__':
    q = 1000003
    A()
    B(2, 3, 2, [(0, 1), (1, 2), (0, 2)]); B(2, 4, 2, [(0, 1), (1, 2), (2, 3)]); B(3, 3, 2, [(0, 1), (1, 2)]); B(2, 4, 2, [(0, 1), (2, 3)])
    for n, D in ((12, 1), (24, 1), (40, 1), (20, 2), (32, 2), (44, 2), (28, 3), (40, 3), (36, 4)):
        m = max(4 * D, math.isqrt(n * D)) + 1; assert 4*D < m and n*D < m*m and 2*m < n
        for name, F in graphs(n, D):
            p0 = construct(n, F, m, q); assert p0 is not None and rigid(n, F, p0, q)
            print(f'C n={n} D={D} m={m} d={n-1-2*m} {name}: certificate and rank ok', flush=True)
    t = 0
    for n, D in ((10, 1), (16, 1), (24, 1), (18, 2), (24, 2), (30, 2), (24, 3), (30, 3), (36, 4), (36, 5)):
        for name, F in graphs(n, D):
            for m in range(1, (n - 2) // 2 + 1):
                p0 = construct(n, F, m, q)
                if p0 is not None: assert rigid(n, F, p0, q); t += 1
    print('D implication ok in', t, 'cases (hypotheses of the theorem not assumed)')
