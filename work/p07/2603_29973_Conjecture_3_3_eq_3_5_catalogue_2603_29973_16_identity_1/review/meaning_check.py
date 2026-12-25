# Independent check of (3.5): exact rational partial sums, then Decimal; standard library only.
from fractions import Fraction as F
from math import comb, log, pi, sqrt
def total(s, N=60):
    H=[F(0)]
    for j in range(1,2*N+1): H.append(H[-1]+F(1,j))
    return sum((F(comb(2*k,k)**2*comb(3*k,k),(-8640)**k)*((9*k+1)*(H[2*k]-2*H[k])+s*F(27*k+13,6*k+3)) for k in range(N)),F(0))
rhs=48*log(3)/(sqrt(15)*pi)
print("printed  (minus):",float(total(-1)))
print("modified (plus): ",float(total(1)))
print("right side:      ",rhs)
