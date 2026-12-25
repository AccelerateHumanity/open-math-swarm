import numpy as np
from fractions import Fraction
N = 4000
L = N * (N + 1) // 2 + 1
s = np.ones(L, dtype=bool); s[:2] = False
for i in range(2, int(L ** .5) + 1):
    if s[i]:
        s[i * i::i] = False
pc = np.cumsum(s)
P = [int(pc[n * (n + 1) // 2]) for n in range(N + 1)]
print("P[0..6]", P[:7])
print("strictly increasing on 1..N:", all(P[i] < P[i + 1] for i in range(1, N)))
pos = {v: i for i, v in enumerate(P)}
ones = []; zeros = []
for n in range(5, N + 1):
    t = P[n]; c = 0
    for k in range(2, n - 1):
        m = pos.get(t - P[k])
        if m is not None and k < m < n:
            c += 1
    if c == 0: zeros.append(n)
    if c == 1: ones.append(n)
print("zeros", zeros); print("ones", ones)
M = 80
seen = {}
for j in range(2, M):
    acc = Fraction(0)
    for k in range(j, M):
        acc += Fraction(1, P[k])
        f = acc - (acc.numerator // acc.denominator)
        seen.setdefault(f, []).append((j, k))
print("collisions", [v for v in seen.values() if len(v) > 1])
