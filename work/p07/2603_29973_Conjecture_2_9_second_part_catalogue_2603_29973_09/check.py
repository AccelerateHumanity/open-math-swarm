from fractions import Fraction
from math import comb
def T(n,b,c):  # coefficient of x^n in (x^2+bx+c)^n
    return sum(comb(n,2*j)*comb(2*j,j)*b**(n-2*j)*c**j for j in range(n//2+1))
def S(p):
    return sum(Fraction(k*comb(2*k,k)*T(k,13,12)*T(2*k,7,3),74**(2*k)) for k in range(p))
from sympy import primerange
for p in primerange(3,400):
    if p%4==3:
        s=S(p); print(p, (s.numerator*pow(s.denominator,-1,p))%p)
print(T(1,13,12),T(2,7,3))
