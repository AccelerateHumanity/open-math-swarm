"""Exact integer check of the counterexample to Conjecture 2.16 of arXiv:2501.04676.
Exponents of e only: Phi(k,n) = e^(|n|-|k|) * I, P and P' constant."""
from fractions import Fraction as F
N = 60
a = lambda n: 1 if n < 0 else -1          # A(n) = e^a(n) * I
for n in range(-N, N + 1):
    s = 0
    for k in range(n, N + 1):             # forward: Phi(k,n) = e^s
        assert s == abs(n) - abs(k) <= -(k - n) + 2 * abs(n)
        # backward from k to n: Phi(n,k) = e^-s
        assert -s <= (n - k) + 2 * abs(k)
        s += a(k)
mul = lambda X, Y: [[sum(X[i][l] * Y[l][j] for l in (0, 1)) for j in (0, 1)] for i in (0, 1)]
P, Q = [[1, 0], [0, 0]], [[1, 0], [1, 0]]
assert mul(P, P) == P and mul(Q, Q) == Q and mul(P, Q) != mul(Q, P)
print("ok: PQ =", mul(P, Q), " QP =", mul(Q, P))
# Example 2.12 as printed has its switch at n = -1 instead of n = 0:
X = {0: 0}; b = lambda n: 1 if n < -1 else -1
for n in range(-1, -5, -1): X[n] = X[n + 1] - b(n)
print("printed A(n): log X(n) for n=-4..0:", [X[n] for n in range(-4, 1)], "(paper: -|n|)")
