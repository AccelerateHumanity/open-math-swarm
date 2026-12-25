import sys
from collections import Counter
from math import gcd
def orbs(a,b):
    lam=[b*(a-i)//a for i in range(1,a)]
    P=[()]
    for l in lam: P=[p+(x,) for p in P for x in range((min(l,p[-1]) if p else l)+1)]
    def row(p):
        q=[0]*len(p)
        for i in range(len(p)):
            if p[i]<lam[i] and (i==0 or p[i-1]>p[i]):
                for j in range(i+1): q[j]=max(q[j],p[i]+1)
        return tuple(q)
    seen=set();c=Counter()
    for p in P:
        if p in seen: continue
        n=0;q=p
        while q not in seen: seen.add(q);n+=1;q=row(q)
        c[n]+=1
    return c
for a,b in [(2,5),(3,4),(3,5),(3,7),(3,8),(4,5),(4,7),(4,9),(5,6),(5,7),(5,8),(5,9),(7,9),(6,11)]: print(a,b,a+b-1,dict(orbs(a,b)))
