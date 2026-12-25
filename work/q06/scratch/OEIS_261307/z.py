from math import gcd
a=1
for n in range(1,3000000):
    if a==0: print(n,7*n+6)
    a=abs(a-gcd(a,7*n+6))
