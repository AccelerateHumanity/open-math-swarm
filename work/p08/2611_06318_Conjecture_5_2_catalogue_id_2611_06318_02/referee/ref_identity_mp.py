# Independent check of the barrier identity with mpmath numerical differentiation (60 digits).
from mpmath import mp, mpf, diff
import random
mp.dps=60; random.seed(11); worst=0
for i in range(300):
    N=random.randint(3,15); s=mpf(random.uniform(-1.99,-0.01)); m=mpf(random.uniform(1.001,6))
    pc=m*(s+N)/(N-2); p=pc*(1+mpf(random.uniform(1e-3,3))); c=mpf(random.uniform(1e-3,10)); r=mpf(10)**random.uniform(-3,3)
    th=s+2; a=th*m/(p-m); A=(a*(N-2-a))**(1/(p-m))
    B=lambda x: A*(c+x**th)**(-1/(p-m))
    V=lambda x: B(x)**m
    L=diff(V,r,2)+(N-1)/r*diff(V,r)+r**s*B(r)**p
    R=-c*a*(a+th)*A**m*r**s*(c+r**th)**(-m/(p-m)-2)
    assert R<0 and B(r)<A*r**(-th/(p-m))
    worst=max(worst,abs(L/R-1))
print("300 sets, max rel err", mp.nstr(worst,3))
