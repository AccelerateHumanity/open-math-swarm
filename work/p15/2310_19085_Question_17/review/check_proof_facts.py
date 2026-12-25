"""Exact checks (no floating point) of the elementary facts used in the disproof.
Numbers a+b*sqrt2+c*sqrt3 are compared through integer square roots at 200 digits;
sin(pi/s) > 0 for s > 0 iff floor(1/s) is even (and the function is odd in s)."""
import random
from fractions import Fraction as F
from math import isqrt
random.seed(1)
D = 10**200
R2, R3 = F(isqrt(2*D*D), D), F(isqrt(3*D*D), D)   # error < 1e-200
def sgn(s):
    """sign of sin(pi/s); s approximated to 1e-198, must not be near a zero 1/n"""
    if s < 0: return -sgn(-s)
    u = 1/s; n = u.numerator//u.denominator
    assert min(u-n, n+1-u) > F(1, 10**100), "too close to a zero"
    return 1 if n % 2 == 0 else -1
def rat(): return F(random.randint(1, 10**4), random.randint(1, 10**3))
# exact witnesses of exists_small
for n in range(1, 300):
    assert sgn(1/(F(1,2)+2*n)) == 1 and sgn(1/(F(3,2)+2*n)) == -1
# negative rational r, b = q+sqrt2 > 0: sign defined (never 0), locally constant in t and b
cnt = {1: 0, -1: 0}
for _ in range(20000):
    r = -rat(); b = random.choice([-1, 1])*rat() + R2
    if b <= 0: continue
    s = r+b; v = sgn(s); cnt[v] += 1
    d = abs(s)**2 / 10**60
    assert sgn(s+d) == v == sgn(s-d)
# Step 3: p a negative irrational; b in Q+sqrt2 arbitrarily near -p with either sign
for p in (-R3, -R3/7, -5*R3+R2, -R2):
    for k in range(1, 40):
        eps = F(1, 10**k); n = 10**k
        for m, want in ((F(1,2), 1), (F(3,2), -1)):
            t = 1/(m+2*n)
            q = F(round((t-p-R2)*10**(3*k+5)), 10**(3*k+5))
            b = q+R2
            assert 0 < p+b < eps and b > 0 and sgn(p+b) == want
print("all checks passed; signs seen", cnt)
