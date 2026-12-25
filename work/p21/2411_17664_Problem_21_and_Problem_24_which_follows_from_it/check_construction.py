"""Runs the inductive construction numerically and checks the claims of the step lemma."""
import numpy as np
N, h, d = 1, {0: 0.0, 1: 0.0}, [1.0]
def mat(h, d):
    n = len(d)
    return np.array([[h.get(i + j, 0.0) * d[i] * d[j] for j in range(n)] for i in range(n)])
def unpair(n):
    s = int(n ** 0.5)
    return (n - s * s, s) if n - s * s < s else (s, n - s * s - s)
for n in range(9):
    k = unpair(n)[0]
    U = mat(h, d)
    D = np.eye(N) - U @ U
    v = D[:, k] / (2 * np.sqrt(D[k, k]))
    M = 2 * N
    h2 = {m: h.get(m, 0.0) for m in range(M)}
    h2.update({M + j: v[j] / d[j] for j in range(N)})
    s = 1.0
    while True:
        d2 = d + [s] * (M - N) + [1.0]
        U2 = mat(h2, d2)
        norm = np.linalg.norm(U2, 2)
        if norm < 1 - (1 - np.linalg.norm(U, 2) ** 2) / 16: break
        s /= 2
    D2 = 1 - (U2[:, k] ** 2).sum()
    assert np.allclose(U2[:N, :N], U) and D2 <= 0.75 * D[k, k] + 1e-12 and norm < 1
    print(f"step {n}: row k={k}, N {N}->{M+1}, s={s:.3g}, ||U||={norm:.6f}, defect {D[k,k]:.5f}->{D2:.5f}")
    N, h, d = M + 1, h2, d2
