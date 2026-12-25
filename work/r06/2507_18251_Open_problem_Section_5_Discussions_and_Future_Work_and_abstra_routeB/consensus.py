"""Constructive proof check: K goods large for all agents, S goods small for all agents, agent i has ratio r[i] > 1.
path(r,K,Smax) follows the construction of the write-up and returns {S: allocation (x,y)}.
Every allocation is tested for EFX (direct) and Pareto-optimality (exact dynamic program, not the pivot lemma)."""
from fractions import Fraction as F
from math import ceil, floor
import random, sys, itertools

def path(r, K, Smax):
    n = len(r); out = {}
    def rec(x, y):
        s = sum(y); assert min(y) >= 0 and sum(x) == K
        out.setdefault(s, set()).add((tuple(x), tuple(y))); return s
    y = None
    for p in range(n):                       # pivot p (0-based), rho = r[p]
        rho = r[p]; eta = n-1-p; tmax = K//(eta+1)
        for t in range(tmax, -1, -1):
            if eta == 0 and t < K: break
            X, f = divmod(K-t, eta) if eta else (0, 0)
            x = [0]*p + [t] + [X]*(eta-f) + [X+1]*f
            G = range(p+1); base = range(p+1, n-f)
            lev = lambda i: rho*x[i] + y[i]
            if t == tmax and p > 0:          # entered from the last state of pivot p-1, same bundles of large goods
                assert x == xlast
                c0 = y[p]
                while p and min(y[:p]) <= rho*x[p] + c0:
                    j = min(range(p), key=lambda i: y[i]); y[j] += 1
                    if rec(x, y) > Smax: return out
                c = y[p+1] if eta else 0
            else:
                v0 = rho*X if f else rho*max(X-1, 0)
                if p == 0 and t == tmax: v0 = rho*t
                y = [max(0, ceil(v0-rho*x[i])) for i in G] + [0]*eta
                s = rec(x, y); c = 0
                if p == 0 and t == tmax: assert s == 0
                else: assert s <= prev_end+1, (r, K, p, t, s, prev_end)
                if s > Smax: return out
            C = ceil(rho)-1
            while True:
                j = min(G, key=lev)
                if eta == 0 or lev(j) <= rho*X + c:
                    y[j] += 1
                    if rec(x, y) > Smax: return out
                elif c < C:
                    for h in base:
                        y[h] += 1
                        if rec(x, y) > Smax: return out
                    c += 1
                else: break
            prev_end = sum(y); xlast = x[:]
    return out

def efx(r, x, y):
    n = len(r)
    return all(r[i]*x[i]+y[i] >= r[i]*x[j]+y[j]-(1 if y[j] else r[i]) for i in range(n) for j in range(n) if x[j]+y[j])

def po(r, x, y):
    """exact: over all transfers of large goods, least total number of small goods needed"""
    n = len(r); K = sum(x); D = {0: (0, 0)}      # used large -> (small needed, -strict)
    S = sum(y)
    for i in range(n):
        N = {}; u = r[i]*x[i]+y[i]
        for k, (s, g) in D.items():
            for z in range(K-k+1):
                w = max(0, ceil(u-r[i]*z)); q = (s+w, min(g, -1 if r[i]*z+w > u else 0))
                if k+z not in N or q < N[k+z]: N[k+z] = q
        D = N
    s, g = D[K]
    return not (s < S or (s == S and g))

if __name__ == "__main__":
    random.seed(int(sys.argv[1])); tests = 0; sizes = {}
    for _ in range(int(sys.argv[2])):
        n = random.randint(2, 5); K = random.randint(0, 9); Smax = random.choice([15, 40])
        pool = [F(random.randint(q+1, q*random.choice([2, 4, 12])), q) for q in [random.randint(1, 7) for _ in range(3)]] + [F(2), F(3), F(101)]
        pool = [z for z in pool if z > 1]
        r = sorted(random.choice(pool) for _ in range(n))
        o = path(r, K, Smax)
        assert all(s in o for s in range(Smax+1)), (r, K, [s for s in range(Smax+1) if s not in o])
        for s, A in o.items():
            for x, y in A:
                assert efx(r, x, y), ("EFX", r, x, y)
                assert po(r, x, y), ("PO", r, x, y)
                tests += 1
    print("instances families", sys.argv[2], "allocations verified", tests)
