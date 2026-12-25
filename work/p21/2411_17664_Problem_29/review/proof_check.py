"""Independent finite check of the counting and assembly steps (finite analogue: the last weight is 0).
For every weight list w in {0,1,2}^N with w[N-1]=0, solve the linear relations
symm, R1, R2, R0 for an N x N matrix a and compute the rank of a random solution.
Expected: an invertible solution exists iff the blocks with word l and with word reversed(l)
are equinumerous for all l. When they are, build the explicit relabelling and check it,
and check an explicit conjugation (block-reversing permutation)."""
import itertools, sys
from collections import Counter
import numpy as np
rng = np.random.default_rng(1)

def blocks(w):
    out, s = [], 0
    for i, x in enumerate(w):
        if x == 0:
            out.append((s, tuple(w[s:i]))); s = i + 1
    return out

def solve_rank(w):
    N = len(w); idx = lambda j, k: j * N + k
    rows = []
    def add(*t):
        r = np.zeros(N * N)
        for c, j, k in t:
            if j < N and k < N: r[idx(j, k)] += c
        rows.append(r)
    for j in range(N):
        for k in range(N):
            add((1, j, k), (-1, k, j))
            add((w[j], j, k + 1), (-w[k], j + 1, k))
            add((w[j], j + 1, k), (-w[k], j, k + 1))
        add((w[j], 0, j))
    u, s, vt = np.linalg.svd(np.array(rows))
    ker = vt[int((s > 1e-9).sum()):]
    if len(ker) == 0: return 0
    a = (rng.normal(size=len(ker)) @ ker).reshape(N, N)
    return np.linalg.matrix_rank(a, tol=1e-7)

def assemble(w):
    B = blocks(w); by = {}
    for s, l in B: by.setdefault(l, []).append(s)
    summands = []; P = np.zeros((len(w),) * 2)
    for l, S in by.items():
        r = l[::-1]; L = len(l)
        if l == r:
            for s in S:
                summands.append(list(range(s, s + L + 1)))
                for i in range(L + 1): P[s + i, s + L - i] = 1
        elif l < r:
            for s, t in zip(S, by[r]):
                summands.append(list(range(s, s + L + 1)) + list(range(t, t + L + 1)))
                for i in range(L + 1): P[s + i, t + L - i] = P[t + L - i, s + i] = 1
    assert sorted(sum(summands, [])) == list(range(len(w)))
    W = np.zeros((len(w),) * 2); V = W.copy()
    for i in range(len(w) - 1): W[i + 1, i] = w[i]
    for c in summands:
        mu = [w[i] for i in c]
        assert mu[-1] == 0 and mu[:-1] == mu[:-1][::-1]
        for x, y in zip(c, c[1:]): V[y, x] = w[x]
    assert (W == V).all()
    assert (P == P.T).all() and (P @ P == np.eye(len(w))).all() and (P @ W.T @ P == W).all()

tot = good = 0
for N in range(1, 8):
    for p in itertools.product((0, 1, 2), repeat=N - 1):
        w = list(p) + [0]
        c = Counter(l for _, l in blocks(w))
        ok = all(c[l] == c[l[::-1]] for l in c)
        assert (solve_rank(w) == N) == ok, w
        if ok: assemble(w); good += 1
        tot += 1
print("weight lists:", tot, "with symmetric block counts:", good, "all checks passed")
