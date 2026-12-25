# Compare the literal Lean definitions (Parks, luckyCount) with a simulation of Definition 1.1 of the
# paper, with Proposition 6.4 and Example 3.1, and test the claim of Question 6.5 on small cases.
import itertools
from math import factorial, comb
from fractions import Fraction

def simulate(a, t, n):
    """Definition 1.1, event by event: after car j parks, car j-t leaves."""
    street = {}; where = {}; out = []
    for j, x in enumerate(a, 1):
        while x in street: x += 1
        if x > n: return None
        street[x] = j; where[j] = x; out.append(x)
        if j - t >= 1: del street[where[j-t]]
    return tuple(out)

def parks(t, a, p, m, n):
    """Lean's Parks, 0-based as in the file."""
    return all(a[i] <= p[i]
        and all(p[j] != p[i] for j in range(m) if j < i and i <= j + t)
        and all(any(j < i and i <= j + t and p[j] == s for j in range(m)) for s in range(n) if a[i] <= s < p[i])
        for i in range(m))

ncmp = 0
for m in range(1, 5):
    for n in range(1, 5):
        if n**(2*m) > 70000: continue
        for t in range(1, m + 2):
            for a in itertools.product(range(n), repeat=m):
                ps = [p for p in itertools.product(range(n), repeat=m) if parks(t, a, p, m, n)]
                s = simulate([x+1 for x in a], t, n)
                assert ps == ([] if s is None else [tuple(x-1 for x in s)]), (m, n, t, a, ps, s)
                ncmp += 1
print("Lean Parks = simulation of Definition 1.1 on", ncmp, "lists (t,m,n,a)")

def counts(m, n, t):
    c = [0]*(m+1)
    for a in itertools.product(range(1, n+1), repeat=m):
        p = simulate(a, t, n)
        if p: c[sum(x == y for x, y in zip(a, p))] += 1
    return c

assert sum(counts(3, 3, 1)) == 21
print("mpf_{m,n}(1), m=1..5, n=1..5:", [[sum(counts(m, n, 1)) for n in range(1, 6)] for m in range(1, 6)])
print("mpf_{m,n}(2), m=1..5, n=1..5:", [[sum(counts(m, n, 2)) for n in range(1, 6)] for m in range(1, 6)])

def newton(vals):
    d = []; v = list(vals)
    while v: d.append(v[0]); v = [y-x for x, y in zip(v, v[1:])]
    return d
for m, top in ((2, 12), (3, 12), (4, 11), (5, 10)):
    for t in range(1, m + 2):
        data = {n: counts(m, n, t) for n in range(m-1, top+1)}
        for n in data:
            if n >= 2 and n >= m - 1 and t <= m-1:
                assert data[n][1] == factorial(t-1)*(n-m+1)*t**(m-t)
                ff = 1
                for i in range(t): ff *= n - i
                assert data[n][m] == ff*(n-t)**(m-t)
        for k in range(1, m):
            d = newton([data[n][k] for n in sorted(data)])
            assert len(d) > k+1 and d[k] != 0 and not any(d[k+1:]), (m, t, k, d)
    print("m =", m, ": degree exactly k from n = m-1 to", top, "for all t <= m+1, 1 <= k <= m-1; Prop. 6.4 agrees")
