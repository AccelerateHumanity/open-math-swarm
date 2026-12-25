from math import gcd
from sympy import isprime, divisors
def H(n):
    l=3
    while True:
        L=l**n-1
        for k in range(2,l):
            if gcd(k**n-1,L)==1: return l,k
        l+=1
def K(n):
    k=2; M=2**n-1
    while gcd(k**n-1,M)!=1: k+=1
    return k
for n in range(1,61):
    h,k=H(n); kk=K(n)
    w=sum(1 for d in divisors(n) if isprime(d+1))
    assert 2**w < h*h, n
    assert n<2 or h<=kk, n
    print(n,h,k,kk,w)
