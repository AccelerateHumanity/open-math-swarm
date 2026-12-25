"""Local search for counterexamples to Conjecture 1.10 of arXiv:2503.09121.
For A,B subsets of Z, the minimum of |A +_R B| over relations R with degree <= D on B equals
|A+B| - maxF where maxF = max |F|, F subset of A+B, |F cap (A+b)| <= D for all b in B.
We compute maxF exactly with CP-SAT and minimise slack = |A+B| - maxF - (|A|+|B|-1-floor(5D/2)).
A negative slack would be a counterexample (rechecked independently)."""
import random, sys, time
from ortools.sat.python import cp_model

def maxF(A, B, D):
    S = sorted({a + b for a in A for b in B})
    Aset = set(A)
    m = cp_model.CpModel()
    x = {s: m.NewBoolVar(str(s)) for s in S}
    for b in B:
        m.Add(sum(x[a + b] for a in A) <= D)
    m.Maximize(sum(x.values()))
    sol = cp_model.CpSolver()
    sol.parameters.num_workers = 1
    sol.parameters.max_time_in_seconds = 20
    st = sol.Solve(m)
    assert st == cp_model.OPTIMAL
    return len(S), int(round(sol.ObjectiveValue())), [s for s in S if sol.Value(x[s])]

def slack(A, B, D):
    if not A or not B or len(B) > len(A):
        return 10**9, None
    sz, f, F = maxF(A, B, D)
    return sz - f - (len(A) + len(B) - 1 - (5 * D) // 2), F

def main():
    D = int(sys.argv[1]); N = int(sys.argv[2]); seed = int(sys.argv[3]); T = float(sys.argv[4])
    rng = random.Random(seed)
    t0 = time.time(); best = 10**9
    while time.time() - t0 < T:
        # random start
        pa = rng.uniform(0.3, 0.9); pb = rng.uniform(0.2, pa)
        A = sorted(i for i in range(N) if rng.random() < pa)
        B = sorted(i for i in range(N) if rng.random() < pb)
        if 0 not in A: A = [0] + A
        if 0 not in B: B = [0] + B
        cur, _ = slack(A, B, D)
        temp = 1.0
        for it in range(400):
            A2, B2 = set(A), set(B)
            k = rng.randint(1, 2)
            for _ in range(k):
                X = A2 if rng.random() < 0.6 else B2
                v = rng.randrange(N)
                X.symmetric_difference_update({v})
            A2, B2 = sorted(A2), sorted(B2)
            v, F = slack(A2, B2, D)
            if v <= cur or rng.random() < pow(2.718, -(v - cur) / temp):
                A, B, cur = A2, B2, v
            temp = max(0.05, temp * 0.99)
            if cur < best:
                best = cur
                print("best", best, "A", A, "B", B, flush=True)
            if cur < 0:
                print("COUNTEREXAMPLE", D, A, B, F, flush=True)
                return
    print("done best", best)

main()
