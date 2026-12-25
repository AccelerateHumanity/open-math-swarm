from sympy import isprime
small=[p for p in range(3,20000) if isprime(p) and p!=17]
sv=[]
for k in range(3001):
    N=(4105*17**k-9)//16
    if all(N%p for p in [2]+small): sv.append(k)
print(sv)
import math
print({m:sorted(set(k%m for k in sv)) for m in [2,3,4,6,8,12,16,24,48]})
