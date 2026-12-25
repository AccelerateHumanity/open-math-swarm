"""Random + local search for counterexamples to the n=3 lower bound
#(int B cap Z^3) >= vol(B) (1-1/b1)(1-2/b2)(1-3/b3),  b1>=b2>=b3>=3,
over anti-blocking polytopes B = {x>=0 : A x <= 1}, A >= 0 (k rows)."""
import numpy as np, itertools, sys
from scipy.spatial import ConvexHull
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)

def vertices(A):
    k = A.shape[0]
    P = np.vstack([A, -np.eye(3)])
    q = np.concatenate([np.ones(k), np.zeros(3)])
    V = []
    for tri in itertools.combinations(range(k + 3), 3):
        M = P[list(tri)]
        if abs(np.linalg.det(M)) < 1e-12: continue
        x = np.linalg.solve(M, q[list(tri)])
        if np.all(P @ x <= q + 1e-9): V.append(x)
    return np.array(V)

def evaluate(A):
    b = 1.0 / A.max(axis=0)          # intercepts
    bs = np.sort(b)[::-1]
    if bs[2] < 3: return None
    V = vertices(A)
    try: vol = ConvexHull(V).volume
    except Exception: return None
    M = int(np.ceil(bs[0]))
    # interior lattice points: positive integer, A x < 1 strictly
    cnt = 0
    xs = np.arange(1, int(np.ceil(b[0])) + 1)
    ys = np.arange(1, int(np.ceil(b[1])) + 1)
    zs = np.arange(1, int(np.ceil(b[2])) + 1)
    X, Y, Z = np.meshgrid(xs, ys, zs, indexing='ij')
    pts = np.stack([X.ravel(), Y.ravel(), Z.ravel()], 1).astype(float)
    ok = np.all(pts @ A.T < 1 - 1e-12, axis=1)
    cnt = ok.sum()
    rhs = vol * (1 - 1 / bs[0]) * (1 - 2 / bs[1]) * (1 - 3 / bs[2])
    if rhs <= 0: return None
    return cnt / rhs, cnt, vol, bs

best = (9, None)
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
    k = rng.integers(1, 6)
    scale = rng.uniform(3, 14)
    A = rng.uniform(0, 1, (k, 3)) ** rng.uniform(0.5, 3) / scale
    A[0] = rng.uniform(0.3, 1, 3) / scale
    r = evaluate(A)
    if r is None: continue
    cur = r[0]
    step = 0.05
    for it in range(1500):
        B = A * np.exp(rng.normal(0, step, A.shape))
        if rng.random() < 0.2:
            i, j = rng.integers(0, k), rng.integers(0, 3)
            B[i, j] *= rng.choice([0.0, 1.0, 2.0])
            if B[i].max() == 0: continue
        if B.max(axis=0).min() == 0: continue
        rr = evaluate(B)
        if rr is None: continue
        if rr[0] <= cur:
            A, cur, r = B, rr[0], rr
        if it % 300 == 299: step *= 0.6
    if cur < best[0]:
        best = (cur, A.copy(), r)
        print(trial, "ratio", cur, "cnt", r[1], "vol", r[2], "b", r[3], flush=True)
        print(A, flush=True)
print("BEST", best)
