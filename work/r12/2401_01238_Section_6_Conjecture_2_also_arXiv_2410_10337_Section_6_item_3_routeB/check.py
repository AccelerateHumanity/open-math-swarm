"""Numerical check of every step of the proof (floating point; the proof itself does not depend on it)."""
import random, sys
from math import log
from itertools import combinations_with_replacement as CR
import numpy as np
r = 1.5
for _ in range(200): r = (r + 2) ** (1 / 3)
L, K = log(r), 1.3 * log(2)
P = {1: 4 / r**3, 2: 1.0, 3: 0.75}
Q = {1: 0.0, 2: K / 2 - L, 3: K - 1.5 * L}
def slack(t):
    x, y, z = (P[i] for i in t)
    w = [(x + y - z) / 2, (x + z - y) / 2, (y + z - x) / 2]
    assert min(w) > 0
    f = lambda u: u * log(u)
    return f(x) + f(y) + f(z) - 2 * sum(map(f, w)) - L * (x + y + z) - K + sum(Q[i] for i in t)
S = {t: slack(t) for t in CR((1, 2, 3), 3)}
print("rho0 =", r)
for t in S: print(t, "%.6f" % S[t])
def rand_graph(n, bias):
    """cubic multigraph with n vertices from a random pairing (one half-loop if n is odd), n subdivisions"""
    ends = [v for v in range(n) for _ in range(3)]; random.shuffle(ends)
    half = [ends.pop()] if len(ends) % 2 else []
    E = [[ends[2 * i], ends[2 * i + 1], 1] for i in range(len(ends) // 2)]
    left = n
    while left:
        e = random.choice(E)
        if e[2] == 1 or random.random() < bias: e[2] += 1; left -= 1
    return E, half
def rho(n, E, half):
    tail, inv, cnt = [], [], n
    def add(u, v):
        k = len(tail); tail.extend([u, v]); inv.extend([k + 1, k])
    deg3 = []
    for u, v, l in E:
        path = [u] + list(range(cnt, cnt + l - 1)) + [v]; cnt += l - 1
        for a, b in zip(path, path[1:]): add(a, b)
    for v in half: inv.append(len(tail)); tail.append(v)
    m = len(tail); assert cnt == 2 * n and m == 5 * n
    B = np.array([[1.0 if tail[inv[f]] == tail[e] and e != inv[f] else 0.0 for e in range(m)] for f in range(m)])
    return max(abs(np.linalg.eigvals(B)))
random.seed(1); worst = 9; bad = 0; N = 0
for _ in range(3000):
    n = random.randint(1, 9); E, half = rand_graph(n, random.choice([0.02, 0.3, 1]))
    parent = list(range(n))          # connectivity
    def find(a):
        while parent[a] != a: a = parent[a]
        return a
    for u, v, _l in E: parent[find(u)] = find(v)
    if len({find(v) for v in range(n)}) > 1: continue
    N += 1
    ty = [[] for _ in range(n)]
    for u, v, l in E: ty[u].append(min(l, 3)); ty[v].append(min(l, 3))
    for v in half: ty[v].append(1)
    tot = sum(S[tuple(sorted(t))] for t in ty)
    lhs = log(rho(n, E, half) / r) * 1.14 * 5 * n    # upper bound for log(rho/rho0) * sum p
    worst = min(worst, lhs - tot); bad += lhs < tot - 1e-6
print(N, "random connected graphs; violations of the quantitative bound:", bad, "; min margin", worst)
