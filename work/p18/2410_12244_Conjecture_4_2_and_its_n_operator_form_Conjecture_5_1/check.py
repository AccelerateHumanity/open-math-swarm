"""Check the counterexample numerically with singular values (numpy)."""
import numpy as np
def S(p, X):  # Tr|X|^p, with rounding noise removed
    s = np.linalg.svd(X, compute_uv=False)
    return sum(t**p for t in s if t > 1e-12)
for p in (0.3, 1, 1.5, 1.9, 2, 2.1, 3, 6):
    for n in (2, 3, 5):
        A = [np.diag([1.0 if i == j else 0 for i in range(n)]) for j in range(n)]
        left = n * sum(S(p, a) ** (2 / p) for a in A) ** (p / 2)
        for name, f in (("printed", 1), ("roots", 2)):
            w = [np.exp(1j * f * np.pi * j / n) for j in range(n)]
            right = sum(S(p, sum(w[j] ** k * A[j] for j in range(n))) for k in range(1, n + 1))
            assert abs(left - n ** (1 + p / 2)) < 1e-9 * left and abs(right - n * n) < 1e-9
            bad = left > right + 1e-9 if p > 2 else left < right - 1e-9
            assert bad == (p != 2)
    A, B = np.diag([1.0, 0]), np.diag([0, 1.0])
    l, r = 2 * (S(p, A) ** (2 / p) + S(p, B) ** (2 / p)) ** (p / 2), S(p, A + B) + S(p, A - B)
    assert abs(2 ** (1 - p / 2) * l - r) < 1e-9  # equality in Theorem 4.7
    print(p, l, r)
print("ok")
