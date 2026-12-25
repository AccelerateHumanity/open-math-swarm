"""Exact sanity checks for the shift counterexample (finite sections; not a proof).
1. Orbit of e_0 under S is e_0, e_1, ... .
2. A linear projection P commuting with S has (Px)_n = sum_{k<=n} x_k phi_{n-k}, phi = P e_0,
   so P^2 = P forces phi*phi = phi. Solve this for the first K coefficients: only phi = 0, 1.
3. Contrast: S+S on two copies (interleaved, i.e. S^2) does have nontrivial such projections.
"""
import sympy as sp
N = 8
S = sp.zeros(N, N)
for i in range(N - 1):
    S[i + 1, i] = 1
e0 = sp.eye(N)[:, 0]
assert all(S**k * e0 == sp.eye(N)[:, k] for k in range(N))
# commutant of the N x N section = lower triangular Toeplitz matrices
X = sp.Matrix(N, N, lambda i, j: sp.Symbol(f"x{i}_{j}"))
sol = sp.solve(list(X * S - S * X), list(X), dict=True)[0]
P = X.subs(sol)
for i in range(N):
    for j in range(N):
        assert sp.expand(P[i, j] - (P[i - j, 0] if i >= j else 0)) == 0
print("commutant is lower triangular Toeplitz, N =", N)
# idempotents, coefficient by coefficient
sols = [[]]
for n in range(N):
    new = []
    for s in sols:
        t = sp.Symbol("t")
        phi = s + [t]
        eq = sp.expand(sum(phi[k] * phi[n - k] for k in range(n + 1)) - t)
        new += [s + [r] for r in sp.solve(eq, t)]
    sols = new
print("idempotent symbols:", sols)
assert sorted(sols) == [[0] * N, [1] + [0] * (N - 1)]
Q = sp.diag(*[1 - i % 2 for i in range(N)])
assert Q * Q == Q and Q * S**2 == S**2 * Q
print("contrast: S^2 has a nontrivial commuting projection; ok")
