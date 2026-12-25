"""Checks for the write-up (graphical model of the forest fire field).
1. random small cases: planarity identity A_n = xi_n cap [L_n, R_n] and R_{m+n} <= R_m + R_n(shift);
2. the law of Y_n in the graphical model against the exact law of the paper's Markov chain (small n);
3. T_n given survival for growing n: mean and standard deviation (should settle, sd -> 0)."""
import random
from collections import Counter
from math import sqrt
import numpy as np

def mark(rng, a, b, g):
    u = rng.random()
    if u < a + b - g: return (1, 1)
    if u < a: return (1, 0)
    if u < g: return (0, 1)
    return (0, 0)

def run(S, w, m, n, lo, hi):
    S = set(S)
    for i in range(m, m + n):
        S = {x for x in range(lo, hi + 1)
             if (w[i, x][0] and x - 1 in S) or (w[i, x][1] and x in S)}
    return S

def small(a, b, g, trials, rng):
    N = 9; lo, hi = -2 * N, 2 * N; viol = 0
    for _ in range(trials):
        w = {(i, x): mark(rng, a, b, g) for i in range(N) for x in range(lo, hi + 1)}
        for n in range(N + 1):
            A = run({0}, w, 0, n, lo, hi)
            # sites x with x - n < lo are affected by the finite window: only 0 <= x <= n is used
            xi = {x for x in run(range(lo, hi + 1), w, 0, n, lo, hi) if 0 <= x <= n}
            left = {x for x in run(range(lo, 1), w, 0, n, lo, hi) if x >= 0}
            right = {x for x in run(range(0, hi + 1), w, 0, n, lo, hi) if x <= n}
            R = max(left, default=0); L = min(right, default=n)
            if A: viol += A != {x for x in xi if L <= x <= R}
        for m in range(1, N):
            n = N - m
            Rm = max((x for x in run(range(lo, 1), w, 0, m, lo, hi) if x >= 0), default=0)
            RN = max((x for x in run(range(lo, 1), w, 0, N, lo, hi) if x >= 0), default=0)
            D = max((x - Rm for x in run(range(lo, Rm + 1), w, m, n, lo, hi) if x >= Rm), default=0)
            viol += RN > Rm + D
    return viol

def exact(a, b, g, N):
    law = {(1,): 1.0}
    for _ in range(N):
        new = Counter()
        for c, p in law.items():
            e = (0,) + c + (0,); outs = {(): p}
            for j in range(len(c) + 1):
                q = {(0, 0): 0, (1, 0): a, (0, 1): b, (1, 1): g}[e[j], e[j + 1]]
                o2 = Counter()
                for k, v in outs.items():
                    if q > 0: o2[k + (1,)] += v * q
                    if q < 1: o2[k + (0,)] += v * (1 - q)
                outs = o2
            new.update(outs)
        law = new
    y = Counter()
    for c, p in law.items(): y[sum(c)] += p
    return y

def big(a, b, g, ns, reps, seed):
    rng = np.random.default_rng(seed); N = max(ns)
    s = np.zeros((reps, N + 2), bool); s[:, 1] = True; out = {}
    for n in range(1, N + 1):
        u = rng.random((reps, n + 1), dtype=np.float32)
        l = s[:, 0:n + 1]; r = s[:, 1:n + 2]
        # index shift: column j+1 holds site j
        new = ((u < a) & l) | ((u >= g - b) & (u < g) & r)
        s = np.zeros((reps, N + 2), bool); s[:, 1:n + 2] = new
        if n in ns: out[n] = s.sum(1)
    return out

if __name__ == "__main__":
    rng = random.Random(1)
    for p in [(.7, .6, .8), (.9, .2, .95), (.8, .7, .95), (.95, .4, 1.), (.55, .5, .56), (.8, .8, 1.), (.95, .1, .95)]:
        print(p, "violations of planarity / subadditivity:", small(*p, 150, rng))
        ex = exact(*p, 8); mc = big(*p, [8], 40000, 5)[8]
        err = max(abs(ex[k] - (mc == k).mean()) for k in range(10))
        print("   exact vs graphical law of Y_8, largest difference: %.4f (noise about 0.003)" % err)
        o = big(*p, [100, 400, 1600], 300, 7)
        for n, y in o.items():
            al = y[y > 0]
            print("   n=%5d  P(Y_n>0)=%.3f" % (n, (y > 0).mean()), end="")
            if len(al): print("  T_n on {Y_n>0}: mean %.4f sd %.4f" % (al.mean() / n, al.std() / n), end="")
            print("   (alpha+beta-1 = %.2f)" % (p[0] + p[1] - 1) if p[2] == 1 else "")
