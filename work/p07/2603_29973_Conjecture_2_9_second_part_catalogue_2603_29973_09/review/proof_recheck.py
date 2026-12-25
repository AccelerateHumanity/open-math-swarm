# Independent recheck: exact integers/rationals, T_n by closed form and by polynomial expansion.
from math import comb, factorial
from fractions import Fraction
def T(n,b,c): return sum(comb(n,2*j)*comb(2*j,j)*b**(n-2*j)*c**j for j in range(n//2+1))
def Tp(n,b,c):
    a=[1]
    for _ in range(n):
        r=[0]*(len(a)+2)
        for i,v in enumerate(a): r[i]+=c*v; r[i+1]+=b*v; r[i+2]+=v
        a=r
    return a[n]
assert all(T(n,b,c)==Tp(n,b,c) for n in range(20) for b,c in((13,12),(7,3)))
a=[1]
for _ in range(2):
    r=[0]*(len(a)+2)
    for i,v in enumerate(a): r[i]+=3*v; r[i+1]+=7*v; r[i+2]+=v
    a=r
print("(x^2+7x+3)^2 coeffs low to high",a)
print("p=3 terms",[(k,k*comb(2*k,k),T(k,13,12),T(2*k,7,3)) for k in range(3)])
S=sum(Fraction(k*comb(2*k,k)*T(k,13,12)*T(2*k,7,3),74**(2*k)) for k in range(3))
print("exact sum p=3",S,"num mod 3",S.numerator%3,"den mod 3",S.denominator%3,"residue",S.numerator*pow(S.denominator,-1,3)%3)
N=600
A=[k*comb(2*k,k)*T(k,13,12)*T(2*k,7,3) for k in range(N)]
bad=[];n=0
for p in range(3,N):
    if p%4==3 and all(p%q for q in range(2,int(p**.5)+1)):
        n+=1; s=sum(A[k]%p*pow(74,-2*k,p) for k in range(p))%p
        if s: bad.append((p,s))
print("primes 3 mod 4 below",N,":",n,"nonzero:",bad)
