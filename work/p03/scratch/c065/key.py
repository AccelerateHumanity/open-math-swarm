import numpy as np, itertools, sys, time
from fractions import Fraction as F
from functools import lru_cache
h=int(sys.argv[1]); mx=int(sys.argv[2]); lim=float(sys.argv[3]); D=(h-1)*(h-2)//2; NP=D+3  # N=0..D+2
t0=time.time()
def pi(P,i):
    # P: array over exponents of x_0..x_{h-1}, size S each. pi_i(x^a y^b)= sum a>=b: x^a y^b+...+x^b y^a ; a<b: -(x^{b-1}y^{a+1}+..+x^{a+1}y^{b-1})
    P=np.moveaxis(P,(i,i+1),(0,1)); S=P.shape[0]; R=np.zeros_like(P)
    for t in range(2*S-1):
        lo=max(0,t-S+1); hi=min(t,S-1); idx=np.arange(lo,hi+1)
        line=P[idx,t-idx]            # by a
        if not line.any(): continue
        # out[c] += line[a] if min(a,t-a)<=c<=max with a>=t-a ; minus for a<b strictly inside
        n=len(idx); d=np.zeros((n+1,)+line.shape[1:],dtype=P.dtype)
        for u,a in enumerate(idx):
            b=t-a
            if a>=b: d[b-lo]+=line[u]; d[a-lo+1]-=line[u]
            else: d[a+1-lo]-=line[u]; d[b-lo]+=line[u]
        R[idx,t-idx]=np.cumsum(d,axis=0)[:n]
    return np.moveaxis(R,(0,1),(i,i+1))
@lru_cache(None)
def kap(al,S):
    for i in range(h-1):
        if al[i]<al[i+1]:
            b=list(al); b[i],b[i+1]=b[i+1],b[i]
            return pi(kap(tuple(b),S),i)
    P=np.zeros((S,)*h,dtype=np.int64); P[al]=1; return P
V=np.array([[N**j for j in range(D+1)] for N in range(D+1)],dtype=float); Vi=np.linalg.inv(V)
@lru_cache(None)
def data(al):
    # array [N][nu] for nu in box (0..mx+1)^h
    m=max(al); out=[]
    for N in range(NP):
        S=N*max(m,1)+1; P=kap(tuple(N*a for a in al),S)
        box=np.zeros((mx+2,)*h,dtype=np.int64)
        w=min(mx+1,m)+1
        if N: box[(slice(0,w),)*h]=P[(slice(0,(w-1)*N+1,N),)*h]
        out.append(box)
    out[0]=(out[1]>0).astype(np.int64)
    kap.cache_clear(); return np.array(out)
def coeffs(A): return np.tensordot(Vi,A[:D+1].astype(float),axes=(1,0))
cnt=0
for al in sorted(itertools.product(range(mx+1),repeat=h),key=sum):
    if max(al)==0: continue
    A=data(al)
    cf=coeffs(A)
    # polynomiality from N=0
    for N in (D+1,D+2):
        pv=sum(cf[j]*N**j for j in range(D+1))
        if np.abs(pv-A[N]).max()>1e-6: print("nonpoly",al,np.argwhere(np.abs(pv-A[N])>1e-6)[0]); break
    for c in range(1,max(al)+1):
        C=[j for j in range(h) if al[j]>=c]
        if len(C)==h: continue
        if c>1 and [j for j in range(h) if al[j]>=c-1]==C: continue
        B=coeffs(data(tuple(a+(j in C) for j,a in enumerate(al))))
        for J in itertools.combinations(range(h),len(C)):
            if any(a>b for a,b in zip(J,C)): continue
            s0=tuple(slice(0,mx+1) for _ in range(h)); s1=tuple(slice(1,mx+2) if j in J else slice(0,mx+1) for j in range(h))
            d=B[(slice(None),)+s1]-cf[(slice(None),)+s0]
            bad=(d.min(axis=0)<-1e-6)&(A[1][s0]>0); cnt+=int((A[1][s0]>0).sum())
            if bad.any():
                nu=np.argwhere(bad)[0]; print("BAD",al,"nu",nu,C,J,d[(slice(None),)+tuple(nu)],flush=True)
    if time.time()-t0>lim: print("time",al,cnt); break
print("done",cnt)
