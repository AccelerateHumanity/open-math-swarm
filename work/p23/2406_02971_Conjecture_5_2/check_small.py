# brute-force check of: (1) DP for F_w(x); (2) maxocc(w) >= F_w(x)/(1+x)^n; (3) min_w F_w(x)^{1/n}/(1+x) for small n
from itertools import combinations, product
from fractions import Fraction as Fr
from collections import Counter
def F_dp(w,x):
    n=len(w); prev=[Fr(1)]*(n+1)
    for i in range(1,n+1):
        cur=[Fr(1)]+[Fr(0)]*n
        for j in range(1,n+1):
            cur[j]=prev[j]+cur[j-1]-prev[j-1]+(x*prev[j-1] if w[i-1]==w[j-1] else 0)
        prev=cur
    return prev[n]
def occs(w):
    c=Counter(); n=len(w)
    for l in range(n+1):
        for P in combinations(range(n),l): c[tuple(w[p] for p in P)]+=1
    return c
x=Fr(1,2); worst={}
for n in range(1,13):
    best=None
    for w in product((0,1),repeat=n):
        F=F_dp(w,x)
        if n<=9:
            c=occs(w); assert F==sum(v*v*x**len(u) for u,v in c.items())
            assert max(c.values())*(1+x)**n>=F
        if best is None or F<best: best=F
    print(n, float(best)**(1/n)/float(1+x))
print("checks passed")
