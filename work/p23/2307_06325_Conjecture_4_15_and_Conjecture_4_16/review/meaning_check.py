# Least period of n -> E'_n(1,1/4) mod p (n>=1), from the coefficients of E_n (recurrence
# on polynomials, differentiated coefficientwise), independent of the closed form for small p;
# the scalar recurrence is used for larger p.
from sympy import primerange, n_order
from math import comb
def scal(p,N):
    x=pow(4,-1,p); e0,e1,d0,d1=1,1,0,0; out=[]
    for _ in range(N):
        out.append(d0)
        e0,e1,d0,d1=e1,(e1-x*e0)%p,d1,(d1-e0-x*d0)%p
    return out
def expl(p,n):  # derivative of sum C(n-i,i)(-x)^i at 1/4
    x=pow(4,-1,p)
    return sum(comb(n-i,i)*(-1)**i*i*pow(x,i-1,p) for i in range(1,n//2+1))%p
def least(a,B):  # a[n], n>=1; candidates 1..B, a true period P=p(p-1) is known, compare one full P window
    P=B
    for T in range(1,B+1):
        if all(a[n+T]==a[n] for n in range(1,P+1)): return T
for p in primerange(5,132):
    P=p*(p-1); a=scal(p,2*P+2)
    if p<=31: assert all(a[n]==expl(p,n) for n in range(0,min(2*P,400)))
    assert all(a[n+P]==a[n] for n in range(1,P+1))
    m=(p&(p+1))==0; T=least(a,P); claim=P//2 if m else P
    assert T==p*n_order(2,p)
    print(p,"Mersenne" if m else "",T,claim,"ok" if T==claim else "FAILS", "claim is a period:",all(a[n+claim]==a[n] for n in range(1,P+1)))
