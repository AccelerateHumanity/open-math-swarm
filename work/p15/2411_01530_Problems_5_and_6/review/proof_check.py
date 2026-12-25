"""Independent check for the PROOF review of Problems 5 and 6 of arXiv:2411.01530.
(a) all labelled graphs, n<=6 : degree gap lemma for all disjoint P,Q (n<=5) and the maximum, from adjacency.
(b) all graphic sequences (Erdos-Gallai), n<=9 : maximum, uniqueness, and every intermediate inequality.
Values of sigma are compared in 60-digit decimals; the integer inequalities exactly."""
from itertools import combinations, combinations_with_replacement as cwr
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
getcontext().prec = 60
EPS = D(10) ** -45
def table(n, c):
    e = D(c.numerator) / D(c.denominator)
    return [D(0)] + [D(k) ** e for k in range(1, n + 1)]
def sig(d, t):
    return sum(t[abs(a - b)] for a, b in combinations(d, 2))
def exps(n):
    return [Fr(1, n), Fr(1, 1000), Fr(1, 10), Fr(1, 2), Fr(9, 10), Fr(999, 1000)]
def anti(n):  # antiregular sequences (sorted up) from the explicit graph i~j iff i+j>=n-1, and its complement
    a = sorted(sum(1 for j in range(n) if j != i and i + j >= n - 1) for i in range(n))
    return a, sorted(n - 1 - x for x in a)
def graphic(d):  # nondecreasing input
    s = d[::-1]; n = len(s)
    if sum(s) % 2: return False
    return all(sum(s[:k]) <= k * (k - 1) + sum(min(x, k) for x in s[k:]) for k in range(1, n + 1))
def seqcheck(n, seqs):
    A = anti(n); assert all(len(set(a)) == n - 1 for a in A)
    T = [table(n, c) for c in exps(n)]
    top = [sig(A[0], t) for t in T]
    for t, m in zip(T, top): assert abs(sig(A[1], t) - m) < EPS
    a = A[0]; cnt = 0; nanti = set()
    for d in seqs:
        cnt += 1
        if len(set(d)) == n - 1: nanti.add(tuple(d))
        for k in range(n // 2 + 1):
            assert sum(d[n-1-i] - d[i] for i in range(k)) <= k * (n - k - 1)
        for t, M in zip(T, top):
            v = sig(d, t)
            assert v <= M + EPS
            assert (abs(v - M) < EPS) == (len(set(d)) == n - 1)
            for i, j in combinations(range(n), 2):
                m = j - i; lam = t[m] - t[m-1]
                assert a[j] - a[i] in (m - 1, m)
                assert t[d[j]-d[i]] - t[a[j]-a[i]] <= lam * ((d[j]-d[i]) - (a[j]-a[i])) + EPS
    assert nanti == {tuple(x) for x in A}
    return cnt
for n in range(2, 7):
    E = list(combinations(range(n), 2)); S = set()
    for mask in range(1 << len(E)):
        d = [0] * n
        for b, (u, v) in enumerate(E):
            if mask >> b & 1: d[u] += 1; d[v] += 1
        S.add(tuple(sorted(d)))
        if n <= 5:
            for k in range(1, n // 2 + 1):
                for P in combinations(range(n), k):
                    for Q in combinations([x for x in range(n) if x not in P], k):
                        assert sum(d[x] for x in P) - sum(d[x] for x in Q) <= k * (n - k - 1)
    eg = {s for s in cwr(range(n), n) if graphic(s)}
    assert eg == S
    print("graphs n", n, "labelled", 1 << len(E), "sequences", seqcheck(n, sorted(S)), flush=True)
for n in range(7, 10):
    print("sequences n", n, seqcheck(n, (s for s in cwr(range(n), n) if graphic(s))), flush=True)
for n in range(2, 60):  # existence and S_m(a) lower bound
    a = anti(n)
    for y in a:
        assert len(set(y)) == n - 1
        for m in range(1, n):
            k = min(m, n - m)
            s = sum(y[i+m] - y[i] for i in range(n - m))
            assert s == sum(y[n-1-i] - y[i] for i in range(k)) == k * (n - k - 1)
print("all passed")
