"""Numerical checks of the lemmas in writeup.md (Beker, Question 3.2)."""
import math, random
from collections import Counter
from bisect import bisect_left, bisect_right
random.seed(1)
def binom_pmf(K): return [math.comb(K,i)/2**K for i in range(K+1)]
# Lemma 1: atoms summed over cells, and window average
for K in list(range(1,60))+[100,250]:
    G=math.isqrt(K-1)+1; f=binom_pmf(K)
    s=sum(max(f[i:i+G]) for i in range(0,K+1,G)); assert s<=7/G and max(f)<=1/math.sqrt(K)+1e-12
print("cell lemma ok")
for K in (4,9,14):
    G=math.isqrt(K-1)+1; w=G**3; f=binom_pmf(K); V=Counter()
    for i,a in enumerate(f):
        for j,b in enumerate(f):
            for k,c in enumerate(f): V[i+G*j+G*G*k]+=a*b*c
    # E g(b+V) <= (343/w) M_w(g): tested on random 0/1 functions
    worst=0
    for _ in range(200):
        N=max(V)+1; d=random.choice([.01,.1,.5]); g=[random.random()<d for _ in range(N)]
        if not any(g): continue
        pre=[0]
        for x in g: pre.append(pre[-1]+x)
        M=max(pre[min(N,t+w)]-pre[max(t,0)] for t in range(-w,N))
        worst=max(worst,sum(V[i] for i in range(N) if g[i])*w/M)
    print("K",K,"max E g * w / M =",round(worst,2),"(claimed <= 343)"); assert worst<=343
# structure: X, energy identity, rho bounds, window bound
for p in (.1,.3,.5,.9):
  for n in (400,800,1600,3200):
    A=[i for i in range(1,n+1) if random.random()<p]
    P={};t=0
    for a in A: t+=a; P[a]=t
    lo=[a for a in A if n<8*a and 4*a<=n]; hi=[a for a in A if 2*a>n]
    rho=Counter()
    for i,u in enumerate(lo):
        for d,u2 in enumerate(lo[i+1:],1):
            s=P[u2]-P[u]; rho[s]+=1; assert 4*s<=n*d and n*d<8*s
    X=0
    for i,v in enumerate(hi):
        for v2 in hi[i+1:]: X+=rho.get(P[v2]-P[v],0)
    F=Counter(P[v]-P[u] for u in lo for v in hi)
    assert sum(c*c for c in F.values())==len(lo)*len(hi)+2*X
    for s,c in rho.items(): assert c<=4*s/n+1
    keys=sorted(k for k,c in rho.items() for _ in range(c)); 
    for _ in range(300):
        w=random.randint(1,n*n//40); tt=random.randint(w,n*n//10)
        if 4*tt<n: continue
        c=bisect_left(keys,tt+w)-bisect_left(keys,tt); assert c<=12*tt/n+1+3*w
    print(p,n,"X/n^2=%.4f max rho=%d |S_F|/|F|=%.3f"%(X/n**2,max(rho.values(),default=0),len(F)/(len(lo)*len(hi))))
