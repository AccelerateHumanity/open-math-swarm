import sys
from math import comb, gcd
def vecs(p,q,N):
    out=[]
    for b in range(0,N+1):
        a0=(-q*b)%p
        for a in range(a0-((a0+N)//p+1)*p, N+1, p):
            if abs(a)+abs(b)<=N and (b>0 or a>0): out.append((a,b))
    return out
def orbit(p,q):
    qi=pow(q,-1,p); return min(q%p,(-q)%p,qi,(-qi)%p)
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
P=int(sys.argv[1]); onlyprime=len(sys.argv)>2
tot=[0,0,0]
for p in range(5,P):
    if onlyprime and not isprime(p): continue
    reps=sorted({orbit(p,q) for q in range(1,p) if gcd(p,q)==1})
    i1={};i2={}
    for q in reps:
        lam=min(abs(a)+abs(b) for a,b in vecs(p,q,2*int((2*p)**.5)+2))
        V=vecs(p,q,lam+1)
        M0=sum(comb(lam,abs(a)) for a,b in V if abs(a)+abs(b)==lam)
        M1=sum(comb(lam+1,abs(a)) for a,b in V if abs(a)+abs(b)==lam+1)
        i1.setdefault((lam,M0),[]).append(q); i2.setdefault((lam,M0,M1),[]).append((q,[v for v in V])) 
    c1=sum(len(v)-1 for v in i1.values()); c2=sum(len(v)-1 for v in i2.values())
    tot[0]+=len(reps); tot[1]+=c1; tot[2]+=c2
    for k,v in i2.items():
        if len(v)>1 and p<200: print(p,k,v)
print(tot)
