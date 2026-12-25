# Exact check over quadratic irrationals alpha=(a+sqrt d)/b (or (a-sqrt d)/b) that only phi has f_alpha(n)=1 for n<=N.
from math import isqrt
def fl(p,q,s,d):            # floor((p+q*sqrt d)/s), s>0, d nonsquare
    r=isqrt(q*q*d)
    if q<0: r=-r-1
    return (p+r)//s
N=3000; surv=[]; cnt=0; worst=(0,None)
for d in range(2,150):
    if isqrt(d)**2==d: continue
    for b in range(1,13):
        for a in range(-40,41):
            for e in (1,-1):
                if fl(a,e,b,d)<0: continue
                cnt+=1
                for n in range(1,N+1):
                    m=fl(a*n,e*n,b,d)
                    if fl((a*a+d)*n,2*a*e*n,b*b,d)-fl(a*m,e*m,b,d)!=1: break
                else: surv.append((a,e,b,d)); continue
                if n>worst[0]: worst=(n,(a,e,b,d))
print(cnt,"parameters; survivors (a,sign,b,d):",surv,"; latest first failure:",worst)
