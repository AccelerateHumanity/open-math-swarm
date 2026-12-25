"""Literal check of Swarm.Statement for small n: exact integer arithmetic in Z[S_n],
0-based indices as in Lean, (s*t)(x) = s(t(x)), t_l = sum_{k>=l} cycle(l,l+1,...,k).
Also computes the exponents with the opposite product convention."""
from math import ceil
from fractions import Fraction
def cyc(n, l, k):
    p = list(range(n))
    for x in range(l, k): p[x] = x + 1
    p[k] = l
    return tuple(p)
def mul(a, b, op):
    r = {}
    for s, c in a.items():
        for t, d in b.items():
            u = tuple(t[x] for x in s) if op else tuple(s[x] for x in t)
            r[u] = r.get(u, 0) + c * d
    return {u: c for u, c in r.items() if c}
def sub(a, b):
    r = dict(a)
    for u, c in b.items(): r[u] = r.get(u, 0) - c
    return {u: c for u, c in r.items() if c}
bad = cases = 0
for n in range(0, 8):
    for op in (False, True):
        t = [{cyc(n, l, k): 1 for k in range(l, n)} for l in range(n)]
        for j in range(n):
            for i in range(j):
                c = sub(mul(t[i], t[j], op), mul(t[j], t[i], op))
                p, m = {tuple(range(n)): 1}, 0
                while p: p = mul(p, c, op); m += 1
                f = min((j+1)-(i+1)+1, ceil(Fraction(n-(j+1), 2)) + 1)
                cases += 1
                if m != f: bad += 1; print("MISMATCH", n, i+1, j+1, op, m, f)
    print("n =", n, "done, cases so far", cases, "mismatches", bad, flush=True)
