"""Exact enumeration of the law fixed by IsForestFire (formulas (2),(4),(6)), rational arithmetic.
Checks total mass, formula (11)/(42) for E Y_n, and inequality (134) of the paper for gamma = 1."""
from fractions import Fraction as F
from itertools import product
def step(law,a,b,g):
    p={(0,0):F(0),(1,0):a,(0,1):b,(1,1):g}; new={}
    for s,w in law.items():
        n=len(s)-1
        q=[p[(s[j-1] if j>=1 else 0, s[j] if j<=n else 0)] for j in range(n+2)]
        for e in product((0,1),repeat=n+2):
            v=w
            for qi,ei in zip(q,e): v*= qi if ei else 1-qi
            if v: new[e]=new.get(e,0)+v
    return new
for a,b,g in [(F(3,5),F(3,5),F(1)),(F(4,5),F(4,5),F(1)),(F(7,10),F(3,5),F(4,5))]:
    law={(1,):F(1)}
    for n in range(1,7):
        ey=sum(w*sum(s) for s,w in law.items()); pr=sum(w*s[i]*s[i+1] for s,w in law.items() for i in range(len(s)-1))
        law=step(law,a,b,g); m=sum(w*sum(s) for s,w in law.items())
        assert sum(law.values())==1 and m==(a+b)*ey-(a+b-g)*pr
        print((str(a),str(b),str(g)),"n",n,"E Y_n",float(m),"bound (134)",float(1+(a+b-1)*n) if g==1 else "-")
# gamma = 1: Y is a birth-death chain on {0,1,..} absorbed at 0 (up ab, down (1-a)(1-b))
for a,b in [(.6,.6),(.8,.8),(.95,.4)]:
    N=3000; d=[0.,1.]+[0.]*(N+1); u=a*b; dn=(1-a)*(1-b)
    for n in range(N):
        e=[0.]*len(d); e[0]=d[0]
        for k in range(1,n+2):
            x=d[k]; e[k+1]+=x*u; e[k-1]+=x*dn; e[k]+=x*(1-u-dn)
        d=e
    print((a,b),"E T_3000",sum(k*x for k,x in enumerate(d))/N,"(a+b-1)^2/(ab)",(a+b-1)**2/(a*b),"a+b-1",a+b-1,"P(Y=0)",d[0],"rhs of (122)",dn/u)
