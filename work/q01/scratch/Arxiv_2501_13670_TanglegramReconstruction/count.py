from fractions import Fraction
from math import factorial
def bp(n,m):
    if n==0: yield []; return
    p=m
    while p>=1:
        if p<=n:
            for r in bp(n-p,p): yield [p]+r
        p//=2
def z(l):
    r=1
    for p in set(l): r*=p**l.count(p)*factorial(l.count(p))
    return r
for n in range(1,13):
    t=Fraction(0)
    for l in bp(n,64):
        q=1
        for i in range(1,len(l)): q*=(2*sum(l[i:])-1)**2
        t+=Fraction(q,z(l))
    print(n,t)
