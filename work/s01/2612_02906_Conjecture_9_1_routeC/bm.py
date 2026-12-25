"""Lower bound b_m(lam) <= c(W_m,lam) from the three cuts of the paper:
 K_{lam',rho}; horizontal m-strips; removals of 2m-1 boxes with <=4 per column (each eta counted once)."""
import sys
from math import prod,sqrt
from functools import lru_cache
from collections import defaultdict
def parts(n,mx=None):
    if mx is None: mx=n
    if n==0: yield ();return
    for k in range(min(n,mx),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def conj(l): return tuple(sum(1 for x in l if x>i) for i in range(l[0])) if l else ()
def strip(lam,k,c):
    """eta with |lam/eta|=k, at most c boxes per column of lam/eta : eta_i>=lam_{i+c}"""
    n=len(lam); L=list(lam)+[0]*c
    out=[]
    suf=[0]*(n+1)
    for i in range(n-1,-1,-1): suf[i]=suf[i+1]+L[i]-L[i+c]
    def rec(i,k,prev,acc):
        if k>suf[i]: return
        if i==n:
            out.append(tuple(x for x in acc if x)); return
        for e in range(min(L[i],prev),max(L[i+c],L[i]-k)-1,-1):
            rec(i+1,k-(L[i]-e),e,acc+[e])
    rec(0,k,10**9,[])
    return out
M=int(sys.argv[1])
b={1:{(1,):1}}
K={1:{(1,):1}}
b[0]={():1}
for m in range(2,M+1):
    N=m*(m+1)//2; b[m]={};K[m]={}
    for l in parts(N):
        K[m][l]=sum(K[m-1].get(e,0) for e in strip(l,m,1))
    for l in parts(N):
        a=K[m][conj(l)]
        h=sum(b[m-1][e] for e in strip(l,m,1))
        t=sum(b[m-2][e] for e in strip(l,2*m-1,4)) if m>=3 else 0
        b[m][l]=max(a,h,t)
    R=sqrt(prod(range(2*m-1,0,-4)))
    rows=sorted((v,l) for l,v in b[m].items())
    print(m,"R=%.1f"%R,"#b<=R:",sum(1 for v,l in rows if v<=R),"of",len(rows))
    byk=defaultdict(lambda:10**18)
    for v,l in rows:
        k=min(N-l[0],N-len(l)); byk[k]=min(byk[k],v)
    print("  min by k:",dict(sorted(byk.items())))
    byk=defaultdict(lambda:(10**18,))
    for v,l in rows:
        if l[0]>=len(l) and l[0]>=m:
            k=N-l[0]; byk[k]=min(byk[k],(v,l))
    print("  wide only:",dict(sorted(byk.items())),flush=True)
