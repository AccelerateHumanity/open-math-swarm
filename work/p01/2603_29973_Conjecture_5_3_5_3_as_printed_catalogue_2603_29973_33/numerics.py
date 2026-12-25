"""Numerical check (not rigorous): the four sums of Conjecture 5.3 to about 60 digits."""
from mpmath import mp, mpf, gamma, taylor, zeta, factorial, sqrt, pi, nstr
mp.dps = 90
def g(x): return (27*x*x+18*x+2)*gamma(3*x+1)**2/((2*x+1)*mpf(729)**x*gamma(x+1)**4*gamma(2*x+1))
L = (zeta(2, mpf(1)/3)-zeta(2, mpf(2)/3))/9
s = [mpf(0)]*4
for k in range(130):
    t = taylor(g, k, 3)
    for j in range(4): s[j] += t[j]*factorial(j)
    if k < 5: print(k, nstr(t[3]*6, 15), nstr(s[3], 15))
print(nstr(s[0]-9*sqrt(3)/(2*pi), 5), nstr(s[1], 5), nstr(s[2]+12*sqrt(3)*pi, 5))
print('third sum', nstr(s[3], 30), ' 1456 L =', nstr(1456*L, 30), ' sum - 1458 L =', nstr(s[3]-1458*L, 5))
