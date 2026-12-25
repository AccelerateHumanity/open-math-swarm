from fractions import Fraction
from math import gcd
def isprime(m):
    return m>1 and all(m%d for d in range(2,int(m**.5)+1))
def primerange(a,b): return [x for x in range(a,b) if isprime(x)]
N=3000
H=Fraction(0); f=1
first={}
for n in range(1,N+1):
    H+=Fraction(1,n); f*=n
    g=gcd(H.numerator,f)
    if g>1 and isprime(g) and g not in first: first[g]=n
ps=list(primerange(3,200))
print({p:first.get(p) for p in ps})
