from fractions import Fraction
from math import comb, lcm
from sympy import bernoulli, primerange, factorint
import sys
# direct def for small n (Mathlib bernoulli: B1=-1/2; denominators same)
def a_direct(n):
    N=n+1; r=1
    for k in range(1,N+1):
        b=Fraction(str(bernoulli(N-k))) if N-k!=1 else Fraction(-1,2)
        r=lcm(r,(comb(N,k)*b).denominator)
    return r
def sp(n,p):
    s=0
    while n: s+=n%p; n//=p
    return s
def D(n,primes):
    r=1
    for p in primes:
        if p>(n+1)//2+1: break
        if sp(n,p)>=p: r*=p
    return r
def rad(m): 
    r=1
    for p in factorint(m): r*=p
    return r
for n in range(0,60):
    assert a_direct(n)==D(n+1,list(primerange(2,n+3))),n
print("formula ok")
M=int(sys.argv[1]); primes=list(primerange(2,M+3))
sol=[n for n in range(1,M) if D(n,primes)==rad(n+1)]
print(sol)
