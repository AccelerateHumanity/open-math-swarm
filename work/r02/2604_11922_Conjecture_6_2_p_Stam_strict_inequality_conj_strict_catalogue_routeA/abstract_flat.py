# Flat block family for the abstract inequality (B): exact feasibility (Fractions), value in floats
from fractions import Fraction as F
import sys
def cost(kp,km,mp,mm):
    n=mp+mm; ap,am=F(kp,mp),F(km,mm)
    if n==kp+km: return None if ap!=am else ap/mp+am/mm
    return ap/mp+am/mm+(am-ap)**2/(n-kp-km)
def ratio(kp,km,mp,mm,p):   # (|s|_p/|u|_p)^q
    return ((mp**(1-p)+mm**(1-p))/(kp**(1-p)+km**(1-p)))**(1/(p-1))
for p in (1.001,1.05,1.2,1.5,1.8,1.95):
    best={}
    for n in range(3,61):
        for mp in range((n+1)//2,n):
            mm=n-mp; L=[(kp,km,cost(kp,km,mp,mm),ratio(kp,km,mp,mm,p)) for kp in range(1,mp+1) for km in range(1,mm+1)]
            L=[x for x in L if x[2] is not None]; R=F(1,mp)+F(1,mm)
            for i,a in enumerate(L):
                for b in L[i:]:
                    if a[3]+b[3]>1+1e-9 and float(a[2]+b[2])<=float(R)+1e-12 and a[2]+b[2]<=R:
                        if a[3]+b[3]>best.get(n,(0,))[0]: best[n]=(a[3]+b[3],(mp,mm),a[:2],b[:2])
        if len(best)>=3: break
    print(p,best,flush=True)
