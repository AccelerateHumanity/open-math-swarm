# 2609.03081: max and value set of |RP(Grid(w))|, meet in the middle
import numpy as np, sys
from itertools import combinations, permutations
from functools import lru_cache
n=int(sys.argv[1]); h=n//2
def prop(v,b):  # v over used-bitmask, row with black col b; placing rook in each across word; then col b is reset
    # returns new vector where col b's bit cleared; requires col b's word above used (or row first)
    for lo,hi in ((0,b),(b+1,n)):
        if hi<=lo: continue
        w=np.zeros_like(v)
        for c in range(lo,hi):
            m=(idx>>c)&1==0
            w[idx[m]|(1<<c)]+=v[idx[m]]
        v=w
    return v
idx=np.arange(1<<n)
def vecs(cols,L):
    # all orders of L rows whose blacks are cols: dict perm->vec
    out={}
    def rec(pref,left,v):
        if not left: out[tuple(pref)]=v; return
        for b in left:
            w=v
            if pref: # column b's word above must be complete: keep only used, then clear
                w=np.zeros_like(v); m=(idx>>b)&1==1; w[idx[m]^(1<<b)]=v[m]
            w=prop(w,b); rec(pref+[b],[c for c in left if c!=b],w)
    v0=np.zeros(1<<n); v0[0]=1
    rec([],list(cols),v0); return out
full=(1<<n)-1
best=0;arg=[];vals=set();mods=[0]*4;small={}
mn=10**18
for cols in combinations(range(n),h):
    # symmetry: skip if reversed colset smaller
    r=tuple(sorted(n-1-c for c in cols))
    if r<cols: continue
    A=vecs(cols,h); 
    B=vecs([c for c in range(n) if c not in cols],n-h)
    ka=list(A);kb=list(B)
    MA=np.array([A[k] for k in ka]);MB=np.array([B[k] for k in kb])[:,::-1]
    use=(MA!=0).any(0)&(MB!=0).any(0)
    P=MA[:,use]@MB[:,use].T
    assert P.max()<2**53
    Pi=P.astype(np.int64); u=np.unique(Pi); vals.update(u.tolist()); mn=min(mn,int(u[0]))
    if u[-1]>=best:
        if u[-1]>best: arg=[]
        best=int(u[-1]); 
        for i,j in zip(*np.where(Pi==best)): arg.append(ka[i]+kb[j][::-1])
S=[[1]]
for i in range(1,n+1): S.append([0]+[ (S[i-1][k] if k<i else 0)*k+S[i-1][k-1] for k in range(1,i+1)])
from math import factorial as f
T={m:sum((S[m][k]*k**(n-2*m)*f(k))**2 for k in range(1,m+1)) for m in range(1,n//2+1)}
print("n",n,"max",best,"args",arg[:8],len(arg),"T",T, "conj holds", best==max(T.values()))
print("3mod4:",sorted(v for v in vals if v%4==3)[:10],"4,12:",[v for v in (4,12) if v in vals],"count",len(vals))
miss=[r for r in range(1,3000) if r%4!=3 and r not in vals and r not in(4,12)]; print("first missing",miss[:15])
