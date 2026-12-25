"""Literal transcription of Swarm.IsGreedy3Subsumfree and Swarm.Statement, tested by brute force."""
from itertools import combinations
def greedy(x, y, z, L):
    a = [x, y, z]; sums = {x + y + z}
    while len(a) < L:
        m = a[-1] + 1
        while m in sums: m += 1
        sums |= {p + q + m for p, q in combinations(a, 2)}
        a.append(m)
    return a
def test(d, g):
    M = 5*g + 2*d; a = greedy(1, g, g+d, g + 3 + 4*(g+1)); S = set(a)
    ex = {1, g, 2*g+d-1, 2*g+d}
    R = lambda z: g+d-2 <= z % M <= 2*g+d-2
    bad = [z for z in range(0, a[-1]+1) if (z in S) != (z in ex or (z >= g+d and R(z)))]
    badprint = [z for z in range(0, a[-1]+1) if (z in S) != (z in ex or (z > g+d and R(z)))]
    N = len(a); r = [v % M for v in a]
    per = lambda s, p: all(r[n+p] == r[n] for n in range(s, N-p))
    minper = next(p for p in range(1, g+2) if per(g+3, p))
    return bad, badprint == [g+d], per(g+3, g+1), minper == g+1, not per(g+2, g+1)
n = 0
for d in range(2, 11):
    for g in range(d+1, d+13):
        t = test(d, g); assert t == ([], True, True, True, True), (d, g, t); n += 1
print(n, "pairs in range: corrected form ok; printed form fails only at g+d; least period g+1; preperiod exactly g+3")
print("outside range, corrected form (mismatches[:5], other flags):")
for d, g in [(4,4),(2,2),(3,3),(5,4),(1,2),(1,5)]:
    try: t = test(d, g); print((d, g), t[0][:5], t[1:])
    except StopIteration: print((d, g), "not periodic with period <= g+1")
