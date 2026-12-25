"""Check (1) the paper's Theorem 1.9 construction for small n, (2) Lemma: if delta >= 3D-1 then
(n-2)D >= m(D-1) + D(D-1) (m=|A|, n=|B|), on random small instances, using exact maxF (CP-SAT)."""
import random, itertools
from ortools.sat.python import cp_model

def maxF(A, B, D):
    S = sorted({a + b for a in A for b in B})
    m = cp_model.CpModel()
    x = {s: m.NewBoolVar(str(s)) for s in S}
    for b in B:
        m.Add(sum(x[a + b] for a in A) <= D)
    m.Maximize(sum(x.values()))
    sol = cp_model.CpSolver(); sol.parameters.num_workers = 1
    assert sol.Solve(m) == cp_model.OPTIMAL
    return len(S), int(round(sol.ObjectiveValue()))

def delta(A, B, D):
    sz, f = maxF(A, B, D)
    return len(A) + len(B) - 1 - (sz - f)

print("Theorem 1.9 construction: does F = C u D respect the degree bound?")
for D in range(1, 7):
    r = D // 2
    for n in range(2 * D, 2 * D + r + 2):
        A = list(range(1, n - D + 1)) + list(range(n - D + r + 1, n + r + 1))
        B = list(range(1, n + 1))
        C = {x + y for x in range(n - D + 1, n - D + r + 1) for y in (1, n)}
        Dd = set(range(2, D + 2)) | set(range(2 * n + r - D + 1, 2 * n + r + 1))
        F = C | Dd
        mx = max(sum(1 for a in A if a + b in F) for b in B)
        print(f"D={D} n={n}: max row load {mx} (<= D? {mx <= D}); exact delta = {delta(A, B, D)}, 5D/2 floor = {5*D//2}")

rng = random.Random(1)
bad = 0; hits = 0
for trial in range(20000):
    D = rng.choice([1, 2])
    N = rng.randint(4, 11)
    A = sorted(set(rng.sample(range(N), rng.randint(2, N))))
    B = sorted(set(rng.sample(range(N), rng.randint(2, len(A)))))
    if len(B) > len(A): continue
    d = delta(A, B, D)
    m, n = len(A), len(B)
    if d >= 3 * D - 1:
        hits += 1
        if not ((n - 2) * D >= m * (D - 1) + D * (D - 1)):
            bad += 1; print("LEMMA FAILS", D, A, B, d)
print("instances with delta >= 3D-1:", hits, "lemma failures:", bad)
