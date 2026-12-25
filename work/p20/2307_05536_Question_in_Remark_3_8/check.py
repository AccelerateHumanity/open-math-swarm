# x = sum c_n (dual basis), c_0 = 0, c_1 = 1, c_n = c_{n//2}/2: coefficients w.r.t. R are delta_{n,1}
import numpy as np
for k in range(2, 11):
    N = 2**k
    c = np.zeros(N); c[1] = 1
    for n in range(2, N): c[n] = c[n//2]/2
    S = np.eye(N)
    for n in range(N): S[n, n//2] -= .5   # (Sc)_n = c_n - c_{n//2}/2
    s = np.linalg.svd(S, compute_uv=False)
    print(N, "l1(c)=", c.sum(), "l2^2(c)=", (c**2).sum(), "l1(Sc)=", abs(S@c).sum(),
          "sing. values in [%.4f, %.4f]" % (s[-1], s[0]))
print("theory: singular values in [1-1/sqrt2, 1+1/sqrt2] =", 1-2**-.5, 1+2**-.5)
