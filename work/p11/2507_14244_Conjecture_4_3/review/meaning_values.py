"""Swarm.f (floor(a^2 n) - floor(a*floor(a n))) against the values printed in the paper (Prop. 4.4, Remark 4.2)."""
from mpmath import mp, mpf, floor, sqrt, pi, e
mp.dps = 60
def f(a, n): return int(floor(a**2*n) - floor(a*floor(a*n)))
T = [("pi", +pi, {1:0,2:1,3:1,4:2,5:2,6:3,7:4}),
     ("e", +e, {7:0,10:0,2:1,3:1,5:1,6:1,9:1,1:2,4:2,8:2,11:3}),
     ("sqrt2", sqrt(2), {1:1,2:2}),
     ("2+sqrt2", 2+sqrt(2), {1:1,2:3,3:0,4:2}),
     ("1+1/sqrt2", 1+1/sqrt(2), {1:1,2:0,7:2})]
for name, a, v in T:
    print(name, all(f(a, n) == w for n, w in v.items()), {n: f(a, n) for n in v})
