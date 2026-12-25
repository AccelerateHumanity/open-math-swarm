# Numerical check of (3.5) in arXiv:2603.29973 as printed and with the sign corrected.
from mpmath import mp, mpf, binomial, log, sqrt, pi, pslq
mp.dps = 90
def H(n): return sum(mpf(1)/j for j in range(1, n+1))
sm = sp = mpf(0)
for k in range(60):
    a = binomial(2*k, k)**2*binomial(3*k, k)/mpf(-8640)**k
    b = (9*k+1)*(H(2*k)-2*H(k)); c = mpf(27*k+13)/(6*k+3)
    sm += a*(b-c); sp += a*(b+c)
rhs = 48*log(3)/(sqrt(15)*pi)
print("printed LHS  ", mp.nstr(sm, 30))
print("corrected LHS", mp.nstr(sp, 30))
print("RHS          ", mp.nstr(rhs, 30))
print("corrected - RHS", mp.nstr(sp-rhs, 5))
