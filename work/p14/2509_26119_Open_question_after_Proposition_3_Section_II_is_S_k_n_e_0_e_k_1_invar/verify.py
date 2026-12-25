"""Checks for writeup.md (python3 verify.py; needs ortools for part 1)."""
import itertools
from math import comb
from ortools.sat.python import cp_model

def far(k, e, x, y):
    return any(sum((a >= k-j) != (b >= k-j) for a, b in zip(x, y)) > 2*e[j] for j in range(k))

def S(k, n, e):
    """Exact S_k(n;e), from the definition through d_H > 2e_j."""
    W = list(itertools.product(range(k+1), repeat=n))
    m = cp_model.CpModel(); v = [m.NewBoolVar('') for _ in W]
    for i in range(len(W)):
        for j in range(i):
            if not far(k, e, W[i], W[j]): m.AddBoolOr(v[i].Not(), v[j].Not())
    m.Maximize(sum(v)); s = cp_model.CpSolver(); s.parameters.num_workers = 2
    s.parameters.max_time_in_seconds = 300
    assert s.Solve(m) == cp_model.OPTIMAL
    return int(s.ObjectiveValue())

print('1. exact values')
v = {(n, e): S(3, n, e) for n in (1, 2, 3, 4) for e in ((1,1,0), (1,0,1), (0,1,1))}
print(v)
assert v[4,(1,1,0)] == v[4,(0,1,1)] == 28 and v[4,(1,0,1)] == 26
assert all(v[n,(1,1,0)] == v[n,(1,0,1)] for n in (1, 2, 3))
for n in (1, 2, 3):                      # Proposition A, k <= 3
    for k in (1, 2, 3):
        for e in itertools.product(range(3), repeat=k):
            z = sum(2*a + 1 <= 1 for a in e); o = sum(a == 1 for a in e)
            assert S(k, n, e) == ((z+1)**3 + o if n == 3 else (z+1)**n), (k, n, e)
print('   n <= 3: formula holds for all k <= 3 and all e in {0,1,2}^k')

print('2. five-word codes of length 2e+2+floor(e/2)')
base = ['00212', '02120', '21200', '12002', '20021']
def ok(ws, e): return all(far(2, (e, e), [int(c) for c in x], [int(c) for c in y])
                          for x, y in itertools.combinations(ws, 2))
for e in range(1, 61):
    t = e//2 + 1; w = 2*e + 2 + e//2
    assert 5*t - w in (1, 3) and ok([(b*t)[:w] for b in base], e)

print('3. coverage of n')
cov = {n for e in range(1, 400) for n in range(2*e + 2 + e//2, 3*e + 2)}
missing = [n for n in range(4, 1000) if n not in cov]; print('   not covered:', missing)
assert missing == [5, 6, 8, 11]

print('4. the exceptional lengths')
C8 = ['00000','00111','00222','11011','11100','12202','21022','22221']
C19 = ['001001','001120','002210','010011','020022','020200','100101','111121','112000','112212',
       '121222','122111','200010','200202','202022','211211','221000','221112','222221']
assert ok(C8, 1) and ok(C19, 1) and len(set(C8)) == 8 and len(set(C19)) == 19
def A(m, e):                             # Plotkin values, d = 2e+1
    if m <= 2*e: return 1
    if m <= 3*e + 1: return 2
    return {(5,1):4, (6,1):8, (7,1):16, (8,2):4, (11,3):4}[m, e]
def prod(a, b, e):                       # upper bound for alpha(G_a x G_b)
    a, b = min(a, b), max(a, b)
    if a <= 2*e: return A(b, e)
    assert a == 3 and e == 1
    return 2*A(b, e)
def B(w, e):                             # lower bound for S_2(w;(e,e))
    if w <= 2*e: return 1
    if (w, e) == (5, 1): return 8
    if (w, e) == (6, 1): return 19
    return 5 if w >= 2*e + 2 + e//2 and (w, e) != (7, 1) else 3
for n, e in ((4,1), (5,1), (6,1), (7,1), (8,2), (11,3)):
    lo = sum(comb(n, w)*B(w, e) for w in range(n+1))
    up = sum(comb(n, m)*prod(m, n-m, e) for m in range(n+1))
    print(f'   n={n} e={e}: S_3(n;(e,e,0)) >= {lo} > {up} >= S_3(n;(e,0,e))'); assert lo > up
print('ALL OK')
