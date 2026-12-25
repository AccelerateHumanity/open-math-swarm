"""Checks for Conjecture 21 of arXiv:2611.26110: the volume formula against the paper's Table 1,
and the termwise inequalities used in the proof, in exact arithmetic."""
from math import comb, prod
def a(n, d, j):
    return comb(n-1+d, d+j-1) * prod(comb(n, k) for k in range(j+1, j+d+1))
def T(n, d):
    return sum(a(n, d, j) for j in range(1, n-d+1))
def NV(n, d):
    return prod(comb(n, k) for k in range(2, n+1)) * T(n, min(d, n-1))
assert [NV(3, d) for d in range(3)] == [12, 36, 54]
assert [NV(4, d) for d in range(4)] == [192, 1248, 6720, 11520]
assert [NV(5, d) for d in range(5)] == [8000, 102500, 1287500, 9625000, 17500000]
M = 60
for n in range(2, M+1):
    for d in range(n-1):
        for j in range(1, n-d):
            assert a(n, d+1, j) * (d+j) == a(n, d, j) * (n+d) * comb(n, d+j+1)
            assert a(n, d+1, j) >= a(n, d, j)
        assert a(n, d+1, 1) >= 2*a(n, d, 1)
        assert a(n, d, 1) * n == a(n, d, n-d) * comb(n, d) * comb(n, d+1)
        assert a(n, d, 1) >= a(n, d, n-d)
        assert T(n, d+1) >= T(n, d)
print("all checks passed for n <=", M)
