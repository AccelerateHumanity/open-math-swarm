"""Route A search: anti-blocking polytopes B={x>=0: a_k.x<=1}, with each facet pushed
outward until it hits a lattice point (maximal body for its interior-point set).
Objective: ratio = #(int B cap Z^3) / (vol(B)(1-1/b1)(1-2/b2)(1-3/b3)), b sorted desc, b3>=3."""
import numpy as np, sys
from scipy.spatial import HalfspaceIntersection, ConvexHull
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
NT = int(sys.argv[2]) if len(sys.argv) > 2 else 200
rng = np.random.default_rng(seed)
G = 40
g = np.arange(1, G + 1)
X, Y, Z = np.meshgrid(g, g, g, indexing='ij')
PTS = np.stack([X.ravel(), Y.ravel(), Z.ravel()], 1).astype(float)

def intercepts(A):
    return 1.0 / A.max(axis=0)

def volume(A):
    b = intercepts(A)
    hs = np.vstack([np.hstack([A, -np.ones((len(A), 1))]),
                    np.hstack([-np.eye(3), np.zeros((3, 1))])])
    ip = b.min() / 20 * np.ones(3)
    hi = HalfspaceIntersection(hs, ip)
    return ConvexHull(hi.intersections).volume

def push(A, sweeps=2):
    A = A.copy()
    for _ in range(sweeps):
        for k in rng.permutation(len(A)):
            V = PTS @ A.T
            others = np.all(np.delete(V, k, axis=1) < 1 - 1e-12, axis=1)
            cand = V[others, k]
            cand = cand[cand >= 1 - 1e-12]
            if len(cand) == 0:
                continue
            s = cand.min()
            A[k] /= s
    return A

def evaluate(A):
    b = intercepts(A)
    if b.max() > G - 2: return None
    bs = np.sort(b)[::-1]
    if bs[2] < 3: return None
    try: vol = volume(A)
    except Exception: return None
    cnt = int(np.all(PTS @ A.T < 1 - 1e-12, axis=1).sum())
    rhs = vol * (1 - 1 / bs[0]) * (1 - 2 / bs[1]) * (1 - 3 / bs[2])
    if rhs <= 1e-9: return None
    return cnt / rhs, cnt, vol, bs

best = (9, None)
for trial in range(NT):
    k = rng.integers(1, 7)
    scale = rng.uniform(3.2, 12)
    A = (rng.uniform(0, 1, (k, 3)) ** rng.uniform(0.3, 3)) / scale
    A[0] = rng.uniform(0.2, 1, 3) / scale
    A = push(A)
    r = evaluate(A)
    if r is None: continue
    cur = r[0]
    step = 0.1
    for it in range(400):
        B = A * np.exp(rng.normal(0, step, A.shape))
        if rng.random() < 0.15 and len(B) < 8:
            B = np.vstack([B, rng.uniform(0, 1, 3) * B.max()])
        if rng.random() < 0.1 and len(B) > 1:
            B = np.delete(B, rng.integers(len(B)), axis=0)
        B = push(B)
        rr = evaluate(B)
        if rr is None: continue
        if rr[0] <= cur:
            A, cur, r = B, rr[0], rr
        if it % 100 == 99: step *= 0.6
    if cur < best[0]:
        best = (cur, A.copy(), r)
        print(trial, "ratio", cur, "cnt", r[1], "vol", r[2], "b", r[3], flush=True)
        print(repr(A), flush=True)
print("BEST", best)
