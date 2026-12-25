# Exact search: for border strip with row lengths gamma (n rows) and theta |- d, find smallest number N of variables
# for which some quadratic form d^beta N(E) has >=2 positive eigenvalues. Uses E = sum_alpha K_{theta,gamma|alpha} p_alpha.
import sys
sys.path.insert(0,"../scratch/c049")
from lor import comps, partitions, Epoly, mono
import numpy as np
def firstfail(M,n,Nmax):
    for N in range(2,Nmax+1):
        for beta in partitions(n-2):
            if len(beta)>N: continue
            b=list(beta)+[0]*(N-len(beta))
            def c(v):
                return M[tuple(sorted([t for t in v if t],reverse=True))]
            Q=np.zeros((N,N))
            memo={}
            for i in range(N):
                for j in range(i,N):
                    k=(b[i],b[j],i==j)
                    if k not in memo:
                        v=b[:]; v[i]+=1; v[j]+=1; memo[k]=c(v)
                    Q[i,j]=Q[j,i]=memo[k]
            ev=np.linalg.eigvalsh(Q)
            if (ev>1e-7*abs(ev).max()).sum()>1: return N,beta,ev[-2:]
    return None
dmax,Nmax=int(sys.argv[1]),int(sys.argv[2])
import collections
best={}
for d in range(2,dmax+1):
    seen={}
    cnt=0
    for g in comps(d):
        n=len(g)
        if n<2: continue
        for th in partitions(d):
            co=Epoly(th,g)
            if not co: continue
            key=(n,tuple(sorted(co.items())))
            if key not in seen: seen[key]=firstfail(mono(co,n),n,Nmax)
            r=seen[key]
            if r:
                cnt+=1
                k=(d,n)
                if k not in best or r[0]<best[k][0]: best[k]=(r[0],g,th,r[1],list(r[2]))
    print(d,"distinct",len(seen),"fails",cnt,{k:v for k,v in best.items() if k[0]==d},flush=True)
