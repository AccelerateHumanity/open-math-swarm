# Independent evaluation of (3.4)/(3.3) with nearby readings, exact rational terms, 60 digits.
from fractions import Fraction as F
from math import comb
from mpmath import mp, mpf, sqrt, log, pi
mp.dps=60
H=[F(0)]
for j in range(1,400): H.append(H[-1]+F(1,j))
def S(br):
    return sum((lambda t: mpf(t.numerator)/t.denominator)(F(comb(2*k,k)**2*comb(3*k,k),(-12)**(3*k))*br(k)) for k in range(130))
R=36*sqrt(3)*log(108)/pi
h=lambda k:(51*k+7)*(3*H[3*k]-7*H[k])
r=lambda k:F(180*k+93,2*k+1)
def out(n,v,rhs): print(n, mp.nstr(v,15), mp.nstr(rhs,15), "diff", mp.nstr(v-rhs,5))
out("printed (3.4)",S(lambda k:h(k)-r(k)),R)
out("plus sign",S(lambda k:h(k)+r(k)),R)
out("rational part inside -(...)",S(lambda k:-(h(k)-r(k))),R)
out("rational part outside coeff absent",S(h),R)
out("base series 12sqrt3/pi",S(lambda k:F(51*k+7)),12*sqrt(3)/pi)
out("(3.3) printed",S(lambda k:(51*k+7)*(H[2*k]+H[k])-F(3*(13*k+7),2*k+1)),-36*sqrt(3)*log(3)/pi)
