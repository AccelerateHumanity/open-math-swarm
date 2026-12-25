# Numerical sanity check of the lemmas and of the closed condition (C) in the write-up.
from mpmath import mp, mpf, exp, log, quad, rgamma, gamma, floor
import random
mp.dps=40
def F(n,s):  # s*prod_{i=1}^{n-1}(1-s/i)
    r=mpf(s)
    for i in range(1,n): r*=1-mpf(s)/i
    return r
random.seed(1)
bad=0
for _ in range(3000):
    n=random.randint(4,300); l=random.randint(1,n-1); s=mpf(random.random())*l
    lam=log(n-1); low=s*(1-s)*exp(-lam*s)-(s*(mpf(l)/(n-1))**s if s>=3 else 0)
    if F(n,s)<low-mpf(10)**-30: bad+=1; print("BAD",n,l,s,F(n,s),low)
print("pointwise violations",bad)
def cond(l,lam):  # positive => sign is right
    L=(1-(1+lam)*exp(-lam))*(1-exp(-lam))**(l-1)*(1-(l+1)/lam)
    R=mpf(l)**3*exp(l+1-3*lam)*(3*lam/(l+1))**(l+1)
    return L,R
for l in range(8,31):
    N=int(floor(mpf(47)/100*3**l)); lam=log(mpf(N-1)); L,R=cond(l,lam); 
    print(l,N,"L=%s R=%s"%(mp.nstr(L,5),mp.nstr(R,5)),L>R)
