# Independent recheck of the proof of not-(3.5): exact rationals for the lemmas, mpmath for values.
from fractions import Fraction as F
from math import comb
from mpmath import mp, mpf, log, sqrt, pi, nstr
mp.dps = 120
N = 400
H = [F(0)]
for n in range(1, 2*N+1): H.append(H[-1] + F(1, n))
r = F(8, 135)
S = F(0); vals = {-1: mpf(0), 1: mpf(0)}; mx = None
q = lambda x: mpf(x.numerator)/x.denominator
for k in range(N):
    a = F(comb(2*k,k)**2*comb(3*k,k), (-8640)**k)
    h = (9*k+1)*(H[2*k]-2*H[k]); c = F(27*k+13, 6*k+3)
    assert 0 <= H[k] <= k and 0 <= c <= 5 and abs(H[2*k]-2*H[k]) <= 2*k
    assert comb(2*k,k) <= 4**k and comb(3*k,k) <= 8**k and abs(a) <= F(2,135)**k
    B = h - c
    assert abs(B) <= 18*k*k+2*k+5
    t = a*B
    if k == 0: assert t == F(-13,3)
    else:
        assert 18*k*k+2*k+5 <= 7*4**k and 54*k*k-30*k-5 > 0
        assert t <= 7*r**k
    if k < 60:                       # exact partial sums S_{k+1}
        S += t; assert S <= F(-23,6) - r**k/2
        mx = S if mx is None else max(mx, S)
        if k < 4: print(k, "t_k =", t, " S =", float(S))
    for s in vals: vals[s] += q(a*(h + s*c))
assert -r**0/2 + 7*r <= -r/2 and F(-13,3) == F(-23,6) - F(1,2)
R = 48*log(3)/(sqrt(15)*pi)
print("lemmas hold for k <", N, "; largest exact partial sum", float(mx))
print("printed  LHS", nstr(vals[-1], 40)); print("RHS         ", nstr(R, 40))
print("plus-sign LHS", nstr(vals[1], 40), " diff", nstr(vals[1]-R, 5))
