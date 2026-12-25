"""Checks facts (1)-(3) for the three-point norm N on J=[q,q+d], with 60-digit arithmetic.
x is linear in y=(rho_q,rho_{q+d/2},rho_{q+d}), N=max|y_i|, so |rho_t'| and |x|, being convex in y,
are maximised over N<=1 at the sign vectors. (3) is equivalent to sup_J |rho_t'| <= (20/d)N."""
import itertools, random
from mpmath import mp, mpf, matrix, cos, sin, pi, sqrt, lu_solve
mp.dps = 60
g  = lambda t: [cos(2*pi*t)/sqrt(2), sin(2*pi*t)/sqrt(2), 1/sqrt(mpf(2))]
dg = lambda t: [-2*pi*sin(2*pi*t)/sqrt(2), 2*pi*cos(2*pi*t)/sqrt(2), mpf(0)]
dot = lambda a, b: sum(a[i]*b[i] for i in range(3))
random.seed(1)
for d in [mpf(1)/7, mpf(1)/8, mpf(1)/20, mpf(1)/100, mpf(10)**-3, mpf(10)**-5, mpf(10)**-8]:
    lip = cj = mpf(0); bound = 2*(1+2/(pi*d)+16/(pi*d)**2)
    for q in [mpf(0), mpf(random.random())]:
        M = matrix([g(q), g(q+d/2), g(q+d)])
        for y in itertools.product([1, -1], repeat=3):
            x = lu_solve(M, matrix(y))
            cj = max(cj, sqrt(dot(x, x)))
            lip = max(lip, max(abs(dot(x, dg(q+d*k/200))) for k in range(201))*d)
    print("d=%s  d*sup|rho'|/N=%s (<=20)  sup|x|/N=%s (<=C_J=%s)" % tuple(mp.nstr(v, 6) for v in (d, lip, cj, bound)))
    assert lip <= 20 and cj <= bound
# (2): |l|<N forces a sign change among the three values
bad = 0
for _ in range(200000):
    y = [random.uniform(-1, 1) for _ in range(3)]
    if abs(sum(y)) < max(map(abs, y)) and (min(y) > 0 or max(y) < 0): bad += 1
print("violations of (2):", bad, " 700*140/200000 =", 700*140/200000)
assert bad == 0
