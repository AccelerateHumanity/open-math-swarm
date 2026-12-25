# Independent numerical check of the proof on random invariant lattice polytopes: counts lattice points of kP
# directly and tests (1) phi_P effective => phi_{mP} effective for m = 2..5, (2) the odd-m section identity,
# (3) nonnegativity of H = (1-t^2)^p Ehr(P^sigma).
import itertools, random, sys
import numpy as np
from scipy.spatial import ConvexHull, QhullError
K = 12
def counts(V, S, c):
    V = np.array(V); eq = ConvexHull(V).equations
    lo, hi = V.min(0), V.max(0); tot, fx = [1], [1]
    for k in range(1, K + 1):
        G = np.array(np.meshgrid(*[np.arange(k*a, k*b+1) for a, b in zip(lo, hi)], indexing='ij')).reshape(len(lo), -1).T
        G = G[(G @ eq[:, :-1].T + k*eq[:, -1] <= 1e-7).all(1)]
        tot.append(len(G)); fx.append(int((G == G @ S.T + k*c).all(1).sum()))
    return tot, fx
def mul(a, b, N): return [sum(a[i]*b[j-i] for i in range(j+1) if i < len(a) and j-i < len(b)) for j in range(N)]
def pw(b, e):
    r = [1]
    for _ in range(e): r = [int(x) for x in np.convolve(r, b)]
    return r
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
swap = np.array([[0, 1], [1, 0]])
types = [('swap2', swap, [0,0]), ('refl2', np.diag([-1,1]), [0,0]), ('refl2 affine', np.diag([-1,1]), [1,0]),
         ('swap3', np.array([[0,1,0],[1,0,0],[0,0,1]]), [0,0,0]), ('swap3-', np.array([[0,1,0],[1,0,0],[0,0,-1]]), [0,0,0]),
         ('swap3- affine', np.array([[0,1,0],[1,0,0],[0,0,-1]]), [0,0,1]), ('neg2', np.diag([-1,-1,1]), [0,0,0]),
         ('neg3', -np.eye(3, dtype=int), [0,0,0]), ('neg3 affine', -np.eye(3, dtype=int), [1,0,0]), ('refl3', np.diag([-1,1,1]), [0,0,0])]
n = eff_n = noneff = 0
for name, S, c in types:
    c = np.array(c); d = len(c)
    q = int(round((d - np.trace(S)) / 2)); p = d + 1 - q
    for _ in range(25):
        V = set()
        for _ in range(random.randint(2, 4)):
            v = np.array([random.randint(-1, 2 if d == 2 else 1) for _ in range(d)])
            V |= {tuple(int(x) for x in v), tuple(int(x) for x in S @ v + c)}
        try: A, L = counts(sorted(V), S, c)
        except (QhullError, ValueError): continue
        n += 1
        num = lambda X, N: (mul(pw([1,-1], d+1), X[0], N), mul(mul(pw([1,-1], p), pw([1,1], q), N), X[1], N))
        h, f = num((A, L), K+1)
        assert all((x-y) % 2 == 0 for x, y in zip(h, f))
        assert min(mul(pw([1,0,-1], p), L, K+1)) >= 0
        eff = all(x >= abs(y) for x, y in zip(h, f)); eff_n += eff; noneff += not eff
        for m in (2, 3, 4, 5):
            N = K//m + 1; hm, fm = num((A[::m], L[::m]), N)
            if eff: assert all(x >= abs(y) for x, y in zip(hm, fm)), (name, V, m)
            if m % 2:
                g, a = [1]*m, [(-1)**i for i in range(m)]
                assert hm == mul(pw(g, d+1), h, K+1)[::m][:N]
                assert fm == mul(mul(pw(g, p), pw(a, q), K+1), f, K+1)[::m][:N]
print('polytopes', n, 'effective', eff_n, 'not effective', noneff, 'all checks passed')
