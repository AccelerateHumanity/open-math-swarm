"""For even D, test A = [0, n-D-2] u [n-D-1+r, n+r-2]-type sets (gap r = D/2 placed one step earlier
than in the paper's Theorem 1.9), B = [0, n-1], computing exact delta via CP-SAT."""
from ortools.sat.python import cp_model
def solve(A, B, D):
    S = sorted({a + b for a in A for b in B})
    m = cp_model.CpModel(); x = {s: m.NewBoolVar(str(s)) for s in S}
    for b in B: m.Add(sum(x[a + b] for a in A) <= D)
    m.Maximize(sum(x.values()))
    sol = cp_model.CpSolver(); sol.parameters.num_workers = 2; sol.parameters.max_time_in_seconds = 120
    st = sol.Solve(m)
    return len(S), int(round(sol.ObjectiveValue())), [s for s in S if sol.Value(x[s])], st == cp_model.OPTIMAL
for D in (2, 4, 6, 8):
    r = D // 2
    for n in range(2 * D, 2 * D + 6):
        best = None
        for g in range(0, n - r + 1):  # gap [g, g+r-1] inside [0, n+r-1]
            A = [x for x in range(n + r) if not (g <= x < g + r)]
            B = list(range(n))
            sz, f, F, opt = solve(A, B, D)
            d = len(A) + len(B) - 1 - (sz - f)
            if best is None or d > best[0]: best = (d, g, F, opt)
        print(f"D={D} n={n}: best delta {best[0]} (floor 5D/2 = {5*D//2}) gap start {best[1]} optimal={best[3]} F={best[2]}", flush=True)
