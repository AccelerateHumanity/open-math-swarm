# Evaluates the Lean definition hStarSeries literally (points x of Z^{n+1} in k*P, points with g x = x, times det(I - t g))
# on the examples of arXiv:2610.17988 where the paper prints phi, including the dilate 2P of Example 5.6.
import numpy as np, sympy as sp
from scipy.spatial import ConvexHull
t = sp.symbols('t')
def phi(V, g, m, K):
    """[phi_{mP}(1), phi_{mP}(g)] up to t^K; V = vertices, last coordinate = height one; g = integer matrix."""
    V = np.array(V); g = np.array(g); N = V.shape[1]
    assert (V[:, -1] == 1).all() and {tuple(v) for v in V @ g.T} == {tuple(v) for v in V} and (g @ g == np.eye(N, dtype=int)).all()
    eq = ConvexHull(V[:, :-1]).equations; lo, hi = V.min(0)[:-1], V.max(0)[:-1]
    a, l = [], []
    for k in range(K + 1):
        s = k * m; tot = fix = 0
        axes = [np.arange(s*x, s*y + 1) for x, y in zip(lo, hi)]
        rest = np.array(np.meshgrid(*axes[1:], indexing='ij')).reshape(N - 2, -1).T
        for x0 in axes[0]:
            X = np.column_stack([np.full(len(rest), x0), rest, np.full(len(rest), s)])
            X = X[(X[:, :-1] @ eq[:, :-1].T + s * eq[:, -1] <= 1e-7).all(1)]
            tot += len(X); fix += int((X @ g.T == X).all(1).sum())
        a.append(tot); l.append(fix)
    out = []
    for M, c in ((np.eye(N, dtype=int), a), (g, l)):
        d = sp.Poly((sp.eye(N) - t * sp.Matrix(M.tolist())).det(method='berkowitz'), t).all_coeffs()[::-1]
        out.append([int(sum(d[i] * c[j-i] for i in range(j+1) if i < len(d))) for j in range(K+1)])
    return out
sq = [(0,0,1),(1,0,1),(0,1,1),(1,1,1)]
print('Ex 2.3', phi(sq, [[-1,0,1],[0,1,0],[0,0,1]], 1, 6))
print('Ex 2.4', phi(sq, [[0,1,0],[1,0,0],[0,0,1]], 1, 6))
P = [(1,0,0,0,0,0,1),(0,0,1,0,0,0,1),(0,1,0,1,1,0,1),(0,0,1,1,1,0,1),(0,0,0,1,0,0,1),(0,0,0,0,0,1,1),(1,1,0,0,1,0,1),(1,1,0,0,0,1,1)]
g = np.zeros((7,7), int); g[6,6] = 1
for i in range(3): g[i,i+3] = g[i+3,i] = 1
print('Ex 5.6  P', phi(P, g, 1, 7))
print('Ex 5.6 2P', phi(P, g, 2, 5))
