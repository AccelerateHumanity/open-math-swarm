from sympy import primerange, legendre_symbol as ls
from math import comb
def T(n,b,c): return sum(comb(n,2*i)*comb(2*i,i)*b**(n-2*i)*c**i for i in range(n//2+1))
bad=0
for p in primerange(5,60):
    M=p*p
    for n in [156816,1584,784,144,48,9]:
      for s in (1,-1):
        N=s*n
        if N%p in (0,16%p,(-16)%p): continue
        L=0
        for k in range(p):
            num=comb(2*k,k)**2*T(2*k,N,64)
            den=pow(N+16,2*k)*16**k
            L=(L+num*pow(den,-1,M))%M
        R=0
        for k in range(p):
            R=(R+comb(2*k,k)**2*comb(4*k,2*k)*pow(N*N%M,-k,M))%M
        e=ls((-N*(N+16))%p,p)
        if (L-e*R)%M: bad+=1; print("FAIL",p,N)
print("bad",bad)
