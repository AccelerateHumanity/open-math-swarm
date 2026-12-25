from math import gcd
import sys
from sympy import isprime
N=int(sys.argv[1])
a=1; zeros=0; bad=[]
for n in range(1,N):
    if a==0 and n>2:
        zeros+=1
        if not isprime(7*n+6): bad.append(n); print("BAD",n,flush=True)
    a=abs(a-gcd(a,7*n+6))
print(zeros,bad[:10],n)
