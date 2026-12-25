"""Independent check for the proof review.
(1) Eventually constant 0/1 sequences coded as Python ints (cofinite sets = negative ints):
    verify the three facts used, on all codes in a window.
(2) isWRep_overlap_iff cannot be tested non-vacuously on finite algebras (no abstractive sets
    there); confirm that vacuity for the 8-element algebra.
(3) The even singletons have no supremum: for each candidate s in the window, exhibit a violation."""
from itertools import combinations
L = 7
W = range(-(1 << L), 1 << L)            # all finite/cofinite sets constant from L on
tail = lambda n: -(1 << n)              # {n, n+1, ...}
le = lambda x, y: x & ~y == 0
# overlap: contact axioms on a smaller window; WB is <=
S = range(-16, 16)
C = lambda x, y: x & y != 0
for x in S:
    assert not C(0, x)
    for y in S:
        assert (not C(x, ~y)) == le(x, y)
        assert C(x, y) == C(y, x)
        if le(x, y) and x: assert C(x, y)
        for z in S:
            if le(x, y) and C(z, x): assert C(z, y)
            if C(x, y | z): assert C(x, y) or C(x, z)
# tails: decreasing; no nonzero lower bound; ultrafilter dichotomy
for n in range(20): assert le(tail(n + 1), tail(n)) and tail(n) != 0
for u in W:
    if u: assert any(not le(u, tail(n)) for n in range(L + 2))
    assert any(le(tail(n), u) for n in range(L + 2)) != any(le(tail(n), ~u) for n in range(L + 2))
# key step: finite nonzero d is incomparable with every nonzero e below a tail past d
for d in range(1, 1 << L):
    n = d.bit_length()
    for e in W:
        e2 = e << n                      # arbitrary (window) set below tail(n)
        if e2: assert not le(e2, d) and not le(d, e2)
# no supremum of the even singletons
for s in W:
    missing = [k for k in range(0, 2 * L + 4, 2) if not s >> k & 1]
    if not missing:
        m = next(k for k in range(1, 2 * L + 5, 2) if s >> k & 1)
        t = s & ~(1 << m)
        assert t != s and le(t, s) and all(t >> k & 1 for k in range(0, 4 * L, 2))
# finite algebra: no abstractive set (every chain of nonzero elements has a nonzero lower bound)
els = range(1, 8); cnt = 0
for r in range(0, 8):
    for A in combinations(els, r):
        if all(le(a, b) or le(b, a) for a, b in combinations(A, 2)):
            cnt += 1; assert any(all(le(x, a) for a in A) for x in els)
print("ok; window", len(W), "sets; chains in 8-element algebra", cnt)
