# exact p-adic valuation of S_p^(k) in Q(i) (min of valuations of real and imaginary parts)
from fractions import Fraction
import sys
def v(x,p):
    if x==0: return 10**9
    n,d=x.numerator,x.denominator; c=0
    while n%p==0: n//=p; c+=1
    while d%p==0: d//=p; c-=1
    return c
def S(p,k):
    re=Fraction(0); im=Fraction(0)
    for n in range(1,p):
        for m in range(1,p):
            N=n*n+m*m
            if N%p==0: continue
            z=complex  # unused
            a,b=1,0
            for _ in range(k): a,b=a*n+b*m, b*n-a*m   # (a+bi)(n-mi)
            D=N**k
            re+=Fraction(a,D); im+=Fraction(b,D)
    return re,im
mk={1:4,2:3,3:2,0:1}
for p,k in [(19,1),(19,5),(19,33),(19,36),(23,41),(23,44),(19,360)]:
    r,i=S(p,k); print(p,k,"m(k)=",mk[k%4],"val=",min(v(r,p),v(i,p)),flush=True)
