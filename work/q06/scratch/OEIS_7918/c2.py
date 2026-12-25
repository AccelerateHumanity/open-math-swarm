import math, sympy
from mpmath import mp, mpf, power
mp.dps=50
# worst n in each gap: n = p+1 where a(n)=next prime q; need q < n^(n^(1/n)) (RHS increasing in n for n>=? check)
N=10**7
ps=list(sympy.primerange(2,N))
worst=1e9
for p,q in zip(ps,ps[1:]):
    n=p+1
    rhs=power(mpf(n),power(mpf(n),1/mpf(n)))
    m=rhs-q
    r=(q-n)/float(rhs-n)
    if r>0.75 or m<=0: print(n,q,float(rhs),r)
# also n=2
print("n=2", 2 < power(2,power(2,0.5)))
# maximal gaps known (p, gap), from Nicely tables
gaps=[(1425172824437699411,1476),(18361375334787046697,1550),(1693182318746371,1132),(804212830686677669,1442),(55350776431903243,1184)]
for p,g in gaps:
    n=p+1; q=p+g
    rhs=power(mpf(n),power(mpf(n),1/mpf(n)))
    print(p,g,float((q-n)/(rhs-n)))
