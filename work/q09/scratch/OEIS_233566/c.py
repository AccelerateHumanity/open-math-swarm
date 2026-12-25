from sympy import isprime, primerange, totient
from sympy import sieve
N=20000
import sympy
phi=list(range(N+1))
for i in range(2,N+1):
    if phi[i]==i:
        for j in range(i,N+1,i): phi[j]-=phi[j]//i
ps=list(primerange(2,N))
b1=[];b2=[]
for n in range(3,N):
    if n>3 and not any(isprime(p*phi[n-p]-1) for p in ps if p<n): b1.append(n)
    if not any(isprime(p*p*phi[n-p]-1) for p in ps if p<n): b2.append(n)
print(b1,b2)
