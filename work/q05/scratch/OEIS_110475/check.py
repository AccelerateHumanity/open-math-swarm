import numpy as np
N=10**7
spf=np.zeros(N+1,dtype=np.int64)
for p in range(2,int(N**0.5)+1):
    if spf[p]==0:
        idx=np.arange(p*p,N+1,p); m=spf[idx]==0; spf[idx[m]]=p
r=np.arange(N+1); prime=(spf==0)&(r>=2); spf[prime]=r[prime]
# a(n)=1 iff n=p^k,k>=2 or n=pq distinct
n=r.copy(); p=spf.copy(); 
q=np.where(n>=2, n//np.maximum(p,1),0)
# q's: case pq distinct: q prime and q!=p ; case p^k: strip
inS=np.zeros(N+1,bool)
inS[(r>=4)&(q>=2)&prime[np.clip(q,0,N)]&(q!=p)]=True
pk=np.zeros(N+1,bool)
pp=2
for pr in np.nonzero(prime)[0]:
    if pr*pr>N: break
    v=pr*pr
    while v<=N: pk[v]=True; v*=pr
inS|=pk
S=np.nonzero(inS)[0]
print(S[:20])
# representable: greedy per m using smallest elements
small=S[:2000]
bad=[]
for m in range(1,N+1):
    ok=False
    for x in small:
        if x>=m: break
        if inS[m-x]: ok=True;break
    if not ok: bad.append(m)
    if len(bad)>50: break
print(bad)
