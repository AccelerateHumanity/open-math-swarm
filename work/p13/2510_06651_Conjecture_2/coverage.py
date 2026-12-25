# fraction of orbits {+-q^{+-1}} covered by the theorem: lambda^2 < p and shortest vector primitive
import sys
from math import gcd, isqrt
def short(p,q):
    best=None; v=None
    B=isqrt(2*p)+2
    for b in range(0,B+1):
        a0=(-q*b)%p
        for a in (a0,a0-p):
            if (a,b)==(0,0): continue
            n=abs(a)+abs(b)
            if best is None or n<best: best,v=n,(a,b)
    return best,v
def orbit(p,q):
    qi=pow(q,-1,p); return min(q%p,(-q)%p,qi,(-qi)%p)
for P in [(5,200),(200,1000),(1000,3000)]:
    tot=cov=totp=covp=0
    for p in range(*P):
        isp=all(p%d for d in range(2,isqrt(p)+1))
        for q in {orbit(p,q) for q in range(1,p) if gcd(p,q)==1}:
            l,v=short(p,q); ok= l*l<p and gcd(*v)==1
            tot+=1; cov+=ok
            if isp: totp+=1; covp+=ok
    print(P, "all p: %d/%d=%.3f"%(cov,tot,cov/tot), "prime p: %d/%d=%.3f"%(covp,totp,covp/totp))
