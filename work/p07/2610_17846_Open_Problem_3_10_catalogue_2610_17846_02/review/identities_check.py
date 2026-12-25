"""Exhaustive small check, in the totally ordered group Z, of the lattice-group facts used in the
proof (each abelian lattice-ordered group is a subdirect product of totally ordered ones; this is a
sanity check, not part of the proof)."""
from itertools import product
R = range(0, 7); cnt = 0
for x, y in product(R, R):
    p, m = max(x, y) - y, max(x, y) - x
    i, s = min(x, y), max(x, y)
    assert min(p, m) == 0 and x == i + p and y == i + m and s == x + m == y + p
    for v in R:
        if min(p, v): continue
        for n in range(9):
            assert min(s, n*p) == min(x, n*p) and min(y, n*p) == min(i, n*p)
            assert min(s, v) == min(y, v) and min(x, v) == min(i, v)
            for z in (x, y, i, s):
                assert min(min(z, n*p), min(z, v)) == 0
                assert min(z, n*p) + min(z, v) <= z
                if n >= 6 and (p or v >= z):   # the net reaches z in Z
                    assert min(z, n*p) + min(z, v) == z
            cnt += 1
# step 4: s,c,r,t with x in [0,te], e = 1 (rational grid, scaled by N)
N = 12
for c, r, s in product(range(N+1), range(1, N+1), range(N+1)):
    if c - r < s <= c:
        t = min(N, c + r)
        for x in range(t + 1):
            assert abs(max(x, s) - c) <= r and 0 <= min(x, s) <= s
            cnt += 1
print("all ok,", cnt, "cases")
