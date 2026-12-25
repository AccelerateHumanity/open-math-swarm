"""Checks for the explicit barrier v = u0^m, u0 = A (c+r^(s+2))^(-1/(p-m)).
Claim: Delta v + r^s v^(p/m) = -c a (a+s+2) K r^s (c+r^(s+2))^(-b-2), K=A^m, b=m/(p-m), a=b(s+2)."""
import sympy as S, random
from mpmath import mp, mpf, diff
r,c,m,p,s,N=S.symbols('r c m p s N',positive=True)
th=s+2; b=m/(p-m); a=b*th
# divide Delta v + r^s v^q by K r^s (c+r^th)^(-b-2); K^(q-1)=a(N-2-a), v^q=K^q (c+r^th)^(-b-1)
R=r**th
lap=-b*th*(N+s)*(c+R)+b*(b+1)*th**2*R      # from v'=-K b th r^(th-1)(c+R)^(-b-1)
print("symbolic:",S.simplify(lap+a*(N-2-a)*(c+R)+c*a*(a+th)))
mp.dps=40; random.seed(3); worst=0; n=0; ntried=0
while n<300:
    ntried+=1
    N_=random.randint(3,14); s_=mpf(random.uniform(-1.95,-.05)); m_=mpf(random.uniform(1.01,5))
    pc=m_*(s_+N_)/(N_-2); p_=pc+mpf(random.uniform(.01,12)); c_=mpf(random.uniform(.01,5))
    b_=m_/(p_-m_); a_=b_*(s_+2); A=(a_*(N_-2-a_))**(1/(p_-m_)); q=p_/m_
    v=lambda x:(A*(c_+x**(s_+2))**(-1/(p_-m_)))**m_
    for x in (mpf('.05'),mpf('.7'),mpf(3),mpf(40)):
        lhs=diff(v,x,2)+(N_-1)/x*diff(v,x)+x**s_*v(x)**q
        rhs=-c_*a_*(a_+s_+2)*A**m_*x**s_*(c_+x**(s_+2))**(-b_-2)
        worst=max(worst,abs(lhs/rhs-1)); assert rhs<0 and v(x)<A**m_*x**(-a_)
    n+=1
print("numeric: 300 parameter sets, max relative error",mp.nstr(worst,3))
# (5.1) region is nonempty in every dimension N>=3
