# Numerical check of the local certificate and of the resulting bound on random graphs.
import numpy as np, random
from math import log
r=[x.real for x in np.roots([1,0,-1,-2]) if abs(x.imag)<1e-12][0]; L=log(r); al=4/r**3
print("rho0",r,"alpha",al)
def E(w):
    S=sum(w); return sum((w[a]+w[b]-S/2)*log(w[a]/(w[a]+w[b]-S/2)) for a in range(3) for b in range(3) if a!=b)
c=5*L-3*log(2)
for j in range(4):
    w=[al]*j+[1.]*(3-j)
    print(j,"E-L*S-2L =",E(w)-L*sum(w)-2*L,">= c(j-1) =",c*(j-1))
random.seed(1); best=9
def rho(n,ed):
    d=[];
    for (u,v) in ed: d+=[(u,v),(v,u)]
    m=len(d);B=np.zeros((m,m))
    for i in range(m):
        for k in range(m):
            if d[i][1]==d[k][0] and k!=i^1: B[i,k]=1
    return max(abs(np.linalg.eigvals(B)))
for t in range(3000):
    n=random.choice([2,4,6,8]); st=[v for v in range(n) for _ in range(3)]+[v for v in range(n,2*n) for _ in range(2)]
    random.shuffle(st); ed=[(st[2*i],st[2*i+1]) for i in range(5*n//2)]
    seen={0};q=[0]
    while q:
        u=q.pop()
        for a,b in ed:
            for x,y in((a,b),(b,a)):
                if x==u and y not in seen: seen.add(y);q.append(y)
    if len(seen)<2*n: continue
    best=min(best,rho(2*n,ed))
print("min rho over random connected samples",best, best>=r-1e-9)
