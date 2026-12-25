import sys
from math import comb, gcd
def short(p,q):
    best=None; vs=[]
    for b in range(0,p+1):
        if best is not None and b>best: break
        a0=(-q*b)%p
        for a in (a0,a0-p):
            if (a,b)==(0,0): continue
            n=abs(a)+abs(b)
            if best is None or n<best: best=n; vs=[]
            if n==best and (b>0 or a>0): vs.append((a,b))
    return best,vs
def orbit(p,q):
    qi=pow(q,-1,p); return min(q%p,(-q)%p,qi,(-qi)%p)
P=int(sys.argv[1])
coll=0
for p in range(3,P):
    reps=sorted({orbit(p,q) for q in range(1,p) if gcd(p,q)==1})
    inv={}
    for q in reps:
        l,vs=short(p,q)
        E=sum(comb(l,abs(a)) for a,b in vs)
        key=(l,E)
        inv.setdefault(key,[]).append((q,vs))
    for k,v in inv.items():
        if len(v)>1:
            coll+=1
            if p<60: print(p,k,v)
print("collisions",coll)
