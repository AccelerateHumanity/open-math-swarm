# Direct check of f_alpha(n)=floor(a^2 n)-floor(a floor(a n)) in high precision.
from mpmath import mp, mpf, floor, sqrt, pi, e
mp.dps = 60
def f(a, n): return int(floor(a*a*n) - floor(a*floor(a*n)))
phi = (1+sqrt(5))/2
print("phi", {f(phi, n) for n in range(1, 100001)})
a = 1+1/sqrt(mpf(2))
print("1+1/sqrt2 at 1,2,7 (paper, Rem. 4.2: 1,0,2):", [f(a, n) for n in (1, 2, 7)])
for name, x in [("pi", pi+0), ("e", e+0), ("sqrt2", sqrt(mpf(2))), ("sqrt3", sqrt(mpf(3))),
                ("1/phi", 1/phi), ("phi^2", phi**2), ("-1/phi", -1/phi), ("2+sqrt2", 2+sqrt(mpf(2)))]:
    print(name, sorted({f(x, n) for n in range(1, 3001)}))
