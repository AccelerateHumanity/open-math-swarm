# column monotonicity: E_{lam+om_r,nu+1_J}-E_{lam,nu} coefficients
import itertools,sys
from fractions import Fraction as F
from functools import lru_cache
sys.setrecursionlimit(10000)
def K(lam,nu):
    # GT count via horizontal strip removal
    cur={tuple(lam):1}
    h=len(lam)
    for i in range(h-1,-1,-1):
        new={}
        for l,c in cur.items():
            # remove horizontal strip of size nu[i], result has <= i parts
            n=len(l); assert n==i+1
            rngs=[range(l[j+1],l[j]+1) for j in range(n-1)]
            tot=sum(l)-nu[i]
            if n==1:
                if tot==0: new[()]=new.get((),0)+c
                continue
            for t in itertools.product(*rngs[:-1]):
                last=tot-sum(t)
                if l[n-1]<=last<=l[n-2]:
                    t=t+(last,); new[t]=new.get(t,0)+c
        cur=new
    return cur.get((),0)
def interp(vals):
    n=len(vals); # vals at 0..n-1 -> coefficients
    A=[[F(x)**j for j in range(n)]+[F(v)] for x,v in enumerate(vals)]
    for i in range(n):
        p=next(r for r in range(i,n) if A[r][i]!=0); A[i],A[p]=A[p],A[i]
        iv=A[i][i]; A[i]=[x/iv for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i]!=0:
                f=A[r][i]; A[r]=[x-f*y for x,y in zip(A[r],A[i])]
    return [A[i][n] for i in range(n)]
@lru_cache(None)
def E(lam,nu,D):
    if D is None: D=0
    return tuple(interp([K([N*x for x in lam],[N*x for x in nu]) for N in range(D+1)]))
def comps(n,h):
    if h==1: yield (n,); return
    for a in range(n+1):
        for r in comps(n-a,h-1): yield (a,)+r
import time
t0=time.time(); lim=float(sys.argv[3]); h=int(sys.argv[1]); mx=int(sys.argv[2]); D=(h-1)*(h-2)//2
cnt=0
for tot in range(1,h*mx+1):
  for lam in itertools.product(range(mx,-1,-1),repeat=h):
    if sum(lam)!=tot or any(lam[i]<lam[i+1] for i in range(h-1)) or lam[-1]>0: continue
    for nu in comps(tot,h):
        if max(nu)>lam[0]: continue
        if K(lam,nu)==0: continue
        for r in range(1,h):
            if lam[0]!=lam[r-1]: continue
            for J in itertools.combinations(range(h),r):
                l2=tuple(x+(i<r) for i,x in enumerate(lam)); n2=tuple(x+(i in J) for i,x in enumerate(nu))
                # symmetric: sort content
                d=[a-b for a,b in zip(E(l2,tuple(sorted(n2)),D),E(lam,tuple(sorted(nu)),D))]
                cnt+=1
                if min(d)<0: print("BAD",lam,nu,r,J,[str(x) for x in d],flush=True)
    if time.time()-t0>lim: print("time",tot,lam,cnt); sys.exit()
print("done",h,mx,cnt)
