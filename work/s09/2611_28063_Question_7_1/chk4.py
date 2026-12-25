from fractions import Fraction as F
from itertools import permutations
from J import N,st
from math import comb
from dp import run
lam=F(28,25)
for A in permutations(range(1,5)):
    B=(A[3],)+A[:3]
    n1=N(A,B,1)+N(B,B,1);n2=N(A,B,2)+N(B,B,2);n3=N(A,B,3)+N(B,B,3)
    r,_=run(A,5);u5=F(sum(r[5]),120)
    v=F(2-n1,5)-lam*F(n2*24,720)-lam**2*F(n3*24,5040)-lam**3/12
    print(A,n1,n2,n3,sum(r[5]),float(v),"lam ok",lam*(1-u5*lam**4)>=1)
# k=5,6
for k in (5,6):
    print(k,[(A,N(A,(A[-1],)+A[:-1],2)+N((A[-1],)+A[:-1],(A[-1],)+A[:-1],2)) for A in permutations(range(1,k+1)) if N(A,(A[-1],)+A[:-1],1)+N((A[-1],)+A[:-1],(A[-1],)+A[:-1],1)])
from math import factorial as f
def tot(k,lam,ds): return sum(lam**(d-1)*F(f(k)*comb(2*d,d),f(k+d))*(F(3,2) if d==k-1 else 1) for d in ds)+lam**(k-1)*F(2,f(k))
for k,l in((5,F(51,50)),(6,F(1003,1000)),(7,F(2001,2000))):
    print(k,float(F(2,k+1)-tot(k,l,range(2,k))),float(F(1,k+1)-tot(k,l,range(2,k))),float(F(1,k+1)-l*F(2*f(k),f(k+2))-tot(k,l,range(3,k))), l*(1-F(2,f(k))*l**(k-1))>=1)
