"""Strong form: find an EFX allocation with a price certificate (implies PO for all ratios; equivalent to PO for integer ratios).
Goods are grouped by type t = set of agents for whom the good is large."""
from ortools.sat.python import cp_model
from fractions import Fraction as F
import random, sys, time, math

def solve(r, types, tl=60, workers=1):
    """r: list of Fraction; types: dict frozenset->count. Returns allocation dict, None (infeasible) or 'unknown'"""
    n = len(r); den = math.lcm(*[a.denominator for a in r]); m = cp_model.CpModel()
    T = list(types); A = range(n); M = sum(types.values())
    z = {(t, i): m.new_int_var(0, types[t], "") for t in T for i in A}
    for t in T: m.add(sum(z[t, i] for i in A) == types[t])
    pos = {}
    for t in T:
        for i in A:
            b = m.new_bool_var(""); pos[t, i] = b
            m.add(z[t, i] >= 1).only_enforce_if(b); m.add(z[t, i] == 0).only_enforce_if(~b)
    val = lambda i, j: sum(z[t, j]*(int(r[i]*den) if i in t else den) for t in T)
    for i in A:
        for j in A:
            if i == j: continue
            small = [pos[t, j] for t in T if i not in t]
            hs = m.new_bool_var(""); 
            if small: m.add_max_equality(hs, small)
            else: m.add(hs == 0)
            m.add(val(i, i) >= val(i, j) - den).only_enforce_if(hs)
            m.add(val(i, i) >= val(i, j) - int(r[i]*den)).only_enforce_if(~hs)
    P = sorted({F(1)} | set(r)); L = len(P)          # price levels
    pr = {t: m.new_int_var(0, L-1, "") for t in T}
    for i in A:
        Li = [t for t in T if i in t]
        lv = P.index(r[i])
        for t in Li:
            m.add(pr[t] <= lv).only_enforce_if(pos[t, i])
            for s in Li:
                if s != t: m.add(pr[t] <= pr[s]).only_enforce_if(pos[t, i])
        for t in T:
            if i not in t: m.add(pr[t] == 0).only_enforce_if(pos[t, i])
        y = sum(z[t, i] for t in T if i not in t)
        for t in Li:                                   # every price of an i-large good is >= r_i or > y_i
            for k in range(lv):
                b = m.new_bool_var("")                 # b: price level of t is <= k
                m.add(pr[t] <= k).only_enforce_if(b); m.add(pr[t] >= k+1).only_enforce_if(~b)
                m.add(y <= math.ceil(P[k])-1).only_enforce_if(b)
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = tl; s.parameters.num_workers = workers
    st = s.solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE): return {(t, i): s.value(z[t, i]) for t in T for i in A if s.value(z[t, i])}
    return None if st == cp_model.INFEASIBLE else "unknown"

def rand(rng, nmax, mmax, frac):
    n = rng.randint(3, nmax)
    pool = [2, 3, 4, 5, 7, 11, 20, 100]
    if frac: pool += [F(21, 20), F(4, 3), F(3, 2), F(5, 3), F(7, 4), F(5, 2), F(7, 2), F(7, 3)]
    pool = rng.sample(pool, rng.randint(2, 3)); r = sorted(F(rng.choice(pool)) for _ in range(n))
    k = rng.randint(2, 5); types = {}; left = rng.randint(n, mmax)
    dens = rng.choice([.3, .5, .7])
    ts = [frozenset(i for i in range(n) if rng.random() < dens) for _ in range(k)]
    if rng.random() < .5: ts[0] = frozenset()
    for _ in range(left):
        t = ts[min(k-1, int(rng.expovariate(rng.choice([.4, 1]))))]; types[t] = types.get(t, 0)+1
    return r, types

if __name__ == "__main__":
    seed, secs, nmax, mmax, frac = map(int, sys.argv[1:6]); rng = random.Random(seed); t0 = time.time(); c = bad = unk = 0; slow = 0
    while time.time()-t0 < secs:
        r, ty = rand(rng, nmax, mmax, frac); t1 = time.time(); a = solve(r, ty); c += 1; slow = max(slow, time.time()-t1)
        if a is None:
            bad += 1; print("NO STRONG", [str(q) for q in r], {tuple(sorted(t)): k for t, k in ty.items()}, flush=True)
            if bad > 15: break
        elif a == "unknown": unk += 1
    print("tested", c, "bad", bad, "unknown", unk, "slowest", round(slow, 1))
