import sys
from sympy import primerange
def is_sonar(f):
    n=len(f)
    for h in range(1,n):
        s=set()
        for i in range(n-h):
            d=f[i+h]-f[i]
            if d in s: return False
            s.add(d)
    return True
bad=[]
for p in primerange(3,700):
    f=[i*i%p for i in range(p+1)]+[p+1]
    if not is_sonar(f): bad.append(p)
print("append p+1 fails for",bad)
