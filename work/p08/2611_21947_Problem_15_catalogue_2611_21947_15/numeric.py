# Numerical value of d_ctr(T, M), T a tetrahedron, M = conv(+-e1,+-e2,+-e3,+-(t,t,t)). Not part of the proof.
import numpy as np, itertools
from scipy.optimize import minimize
from scipy.spatial import ConvexHull
rng = np.random.default_rng(0)
def dctr(p, starts=30):
    Q = np.vstack([p, -p]); E = ConvexHull(Q).equations
    H = np.unique(np.round(-E[:, :3] / E[:, 3:], 10), axis=0)      # M = {h.x <= 1}
    def g(x):   # vertices v_j, barycentric coordinates of +-p nonnegative, h.v_j <= lam
        V = x[:12].reshape(4, 3); A = np.vstack([np.ones(4), V.T])
        if abs(np.linalg.det(A)) < 1e-9: return -np.ones(4 * len(Q) + 4 * len(H))
        b = np.linalg.solve(A, np.vstack([np.ones(len(Q)), Q.T]))
        return np.r_[b.ravel(), (x[12] - V @ H.T).ravel()]
    best = 99
    for _ in range(starts):
        V = rng.normal(size=(4, 3)); V -= V.mean(0)
        b = np.linalg.solve(np.vstack([np.ones(4), V.T]), np.vstack([np.ones(len(Q)), Q.T]))
        V *= 4 * np.abs(b - .25).max() * 1.01
        o = minimize(lambda x: x[12], np.r_[V.ravel(), (V @ H.T).max()], jac=lambda x: np.eye(13)[12],
                     constraints=[dict(type='ineq', fun=g)], method='SLSQP', options=dict(maxiter=400, ftol=1e-11))
        if g(o.x).min() > -1e-7: best = min(best, o.fun)
    return best
for t in (1, 1.5, 2, 3): print(t, dctr(np.vstack([np.eye(3), [t] * 3])), flush=True)
print('octahedron', dctr(np.eye(3)))
