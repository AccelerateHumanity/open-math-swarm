# Exact check for arXiv:2302.04022 Conjecture 4.1 (standard library only)
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from itertools import combinations
@lru_cache(None)
def mn(la,mu):               # Murnaghan-Nakayama with beta-sets
    if not mu: return 1
    m=len(la); B=[la[i]+m-1-i for i in range(m)]; k=mu[0]; t=0
    for b in B:
        if b>=k and b-k not in B:
            s=sum(1 for x in B if b-k<x<b)
            N=sorted([x for x in B if x!=b]+[b-k],reverse=True)
            t+=(-1)**s*mn(tuple(N[i]-(m-1-i) for i in range(m)),mu[1:])
    return t
def chis(n,k):               # closed forms, normalised characters on a k-cycle
    c=n-k; s=(-1)**(k-1)
    return (F(c-1,n-1), F(s*(c*(c-3)+2*(k==2)),n*(n-3)),
            F(c*(c-2)*(c-4)-3*(k==3),n*(n-2)*(n-4)))
for n in range(7,14):
    sh=[(n-1,1),(2,2)+(1,)*(n-4),(n-3,2,1)]
    for k in range(2,n):
        mu=(k,)+(1,)*(n-k)
        assert tuple(F(mn(z,mu),mn(z,(1,)*n)) for z in sh)==chis(n,k)
print("closed forms agree with Murnaghan-Nakayama, 7<=n<=13")
for n in range(7,202,2):
    R=F((2*n-5)*(n-5),3*(n-3))
    for k in range(2,n):
        a,b,z=chis(n,k); h=(b-z)+R*(a-z); c=n-k
        if k==n-1: assert h==0 and b>z
        else: assert h>0
        G=F((2*n-5)*(n-5)*n*(c-1),n-1)-2*c*(c-2)*(c-4)
        G+= 3*(-1)**(k-1)*(c*(c-3)+2*(k==2))+6*(k==3)
        assert 3*n*(n-3)*h==G
print("key inequality exact for all odd 7<=n<=201")
for n in (7,9,11,13):
    w=[factorial(n)//factorial(n-k)//k for k in range(n+1)[1:]]
    for r in range(n-1):
        for J in combinations(range(2,n-1),r):
            I=J+(n-1,)
            L=[sum(w[k-1]*chis(n,k)[i] for k in I) for i in range(3)]
            assert L[2]<max(L[:2])
print("conjecture checked for every I, n=7,9,11,13")
