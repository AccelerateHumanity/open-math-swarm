"""Scan simplices conv(0, p e1, q e2, r e3), p>=q>=r>=3: ratio G(int)/RHS."""
import numpy as np
def G_int(p, q, r):
    c = 0
    for z in range(1, int(np.ceil(r))):
        for y in range(1, int(np.ceil(q))):
            s = 1 - y / q - z / r
            if s <= 0: break
            # x >=1 with x < p s
            c += max(0, int(np.ceil(p * s - 1e-12)) - 1)
    return c
best = []
vals = np.arange(3.0, 12.0, 0.05)
res = []
for r in vals:
    for q in vals[vals >= r - 1e-9]:
        for p in [q, q + 0.5, q + 1, q + 2, q + 4, 1.5 * q, 2 * q, 3 * q, 30.0, 100.0]:
            if p < q: continue
            rhs = p * q * r / 6 * (1 - 1 / p) * (1 - 2 / q) * (1 - 3 / r)
            if rhs <= 0: continue
            g = G_int(p, q, r)
            res.append((g / rhs, p, q, r, g, rhs))
res.sort()
for t in res[:25]: print(t)
