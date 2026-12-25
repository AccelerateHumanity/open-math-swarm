# Exact partial sums / high-precision check of (3.4) as printed (sign -1) and corrected (sign +1),
# and of (3.3).
from mpmath import mp, mpf, sqrt, log, pi, binomial
mp.dps = 90
def H(n): return sum(mpf(1)/j for j in range(1, n+1))
def S(f, N=90):
    return sum(binomial(2*k,k)**2*binomial(3*k,k)/mpf(-1728)**k*f(k) for k in range(N))
rhs = 36*sqrt(3)*log(108)/pi
for s in (-1, 1):
    v = S(lambda k: (51*k+7)*(3*H(3*k)-7*H(k)) + s*mpf(180*k+93)/(2*k+1))
    print("sign", s, "LHS", mp.nstr(v, 30), "RHS", mp.nstr(rhs, 30), "diff", mp.nstr(v-rhs, 5))
v = S(lambda k: (51*k+7)*(H(2*k)+H(k)) - mpf(39*k+21)/(2*k+1))
print("(3.3) diff", mp.nstr(v+36*sqrt(3)*log(3)/pi, 5))
