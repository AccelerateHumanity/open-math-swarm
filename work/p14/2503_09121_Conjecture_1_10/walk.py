"""Plateau random walk / annealing for counterexamples to Conj 1.10 (arXiv:2503.09121).
slack = |A+B| - maxF - (|A|+|B|-1-floor(5D/2)); negative slack = counterexample.
maxF computed exactly by CP-SAT. Usage: walk.py D NA NB seconds seed"""
import random, sys, time, math
from ortools.sat.python import cp_model
D, NA, NB, T, seed = map(int, sys.argv[1:6])
random.seed(seed)
cache = {}
def maxF(A, B):
    key = (A, B)
    if key in cache: return cache[key]
    S = sorted({a + b for a in A for b in B})
    m = cp_model.CpModel()
    x = {s: m.NewBoolVar('') for s in S}
    for b in B:
        m.Add(sum(x[a + b] for a in A) <= D)
    m.Maximize(sum(x.values()))
    sol = cp_model.CpSolver(); sol.parameters.num_workers = 1; sol.parameters.max_time_in_seconds = 30
    st = sol.Solve(m); assert st == cp_model.OPTIMAL
    r = (len(S), int(round(sol.ObjectiveValue())))
    if len(cache) < 200000: cache[key] = r
    return r
def slack(A, B):
    if not A or not B or len(B) > len(A): return 99
    sz, f = maxF(A, B)
    return sz - f - (len(A) + len(B) - 1 - (5 * D) // 2)
def norm(X):
    mn = min(X); return tuple(sorted(x - mn for x in X))
r = D // 2
def start():
    n = random.randint(max(2*D+2, 6), NB)
    G = set(range(D+1, D+r+1))
    A = [a for a in range(n + r) if a not in G]
    B = list(range(n))
    return tuple(A), tuple(B)
A, B = start(); cur = slack(A, B); t0 = time.time(); it = 0; best = cur
hist = {}
while time.time() - t0 < T:
    it += 1
    A2, B2 = set(A), set(B)
    for _ in range(random.choice([1,1,1,2,2,3])):
        if random.random() < 0.5:
            x = random.randrange(NA); A2 ^= {x}
        else:
            x = random.randrange(NB); B2 ^= {x}
    if not A2 or not B2: continue
    A2, B2 = norm(A2), norm(B2)
    if max(A2) >= NA or max(B2) >= NB: continue
    s = slack(A2, B2)
    if s < 0:
        print("COUNTEREXAMPLE", D, A2, B2, s, flush=True)
    temp = 0.4
    if s <= cur or random.random() < math.exp(-(s - cur) / temp):
        A, B, cur = A2, B2, s
    if cur >= 4 and random.random() < 0.01:
        A, B = start(); cur = slack(A, B)
    hist[cur] = hist.get(cur, 0) + 1
    if it % 5000 == 0:
        print(it, round(time.time()-t0), "cur", cur, len(A), len(B), sorted(hist.items())[:5], flush=True)
print("done", it, sorted(hist.items()))
