"""Transcribes the Lean definitions skel/Koz/shift/Koz2/NV literally and compares NV
(dimension by exact rank, volume by Qhull on the varying coordinates) with F(n, min(d, n-1))
of solution.lean and with Table 1 of arXiv:2611.26110."""
from math import comb, prod, factorial
from itertools import product
import numpy as np, sympy
from scipy.spatial import ConvexHull
def skel(n, j): return [comb(n, k) if k <= j else 0 for k in range(n+1)]
def shift(n, d, N, x): return [x[k-d] if d <= k and k-d < n+1 else 0 for k in range(N+1)]
def NV(n, d):
    N = n+d
    A = [shift(n, 0, N, skel(n, j)) for j in range(1, n+1)]
    B = [shift(n, d, N, skel(n, j)) for j in range(1, n+1)]
    P = np.array([[a+b for a, b in zip(u, v)] for u, v in product(A, B)])
    D = sympy.Matrix((P-P[0]).tolist()).rank()
    U = [k for k in range(N+1) if len(set(P[:, k])) > 1]
    assert len(U) == D      # affine hull parallel to a coordinate subspace
    if D == 0: return D, 1
    Q = P[:, U].astype(float)
    if D == 1: return D, round(Q.max()-Q.min())
    s = Q.max(0)-Q.min(0)
    return D, ConvexHull(Q/s, qhull_options="QJ" if D > 4 else "Qt").volume*float(np.prod(s))*factorial(D)
def F(n, e):
    return sum(comb(n-1+e, e+j)*prod(comb(n, i+2) for i in range(e+j))*prod(comb(n, j+2+i) for i in range(n-1-j)) for j in range(n-e))
T1 = {3: [12, 36, 54], 4: [192, 1248, 6720, 11520], 5: [8000, 102500, 1287500, 9625000, 17500000]}
for n in range(1, 6):
    for d in range(0, n+2 if n < 5 else 4):
        D, v = NV(n, d); f = F(n, min(d, n-1))
        t = T1[n][min(d, n-1)] if n in T1 else None
        assert abs(v-f) <= 1e-4*f and t in (None, f), (n, d, v, f, t)
        print(n, d, "D =", D, "NV =", v, "formula", f, "table", t)
