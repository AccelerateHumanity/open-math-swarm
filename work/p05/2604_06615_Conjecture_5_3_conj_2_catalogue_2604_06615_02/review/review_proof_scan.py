"""Extra: least N at which N(E^theta) fails the eigenvalue condition, over all border strips with d<=dmax boxes,
all theta, all derivatives (beta partition of n-2). Uses E^theta = sum over compositions alpha of the rows of
K(theta, merged row sizes) p_alpha (checked against the permutation sum below). Exact inertia. Usage: dmax Nmax"""
import sys, itertools as it
from fractions import Fraction as Fr
from collections import Counter
from functools import lru_cache
import numpy as np
dmax,Nmax=int(sys.argv[1]),int(sys.argv[2])
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield(); return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield (k,)+p
def comps(n):
    if n==0: yield(); return
    for k in range(1,n+1):
        for c in comps(n-k): yield (k,)+c
@lru_cache(None)
def K(nu,mu):
    if not mu: return int(sum(nu)==0)
    t=0; k=mu[-1]
    def rec(i,left,cur):
        nonlocal t
        if i==len(nu):
            if left==0: t+=K(tuple(cur),mu[:-1])
            return
        lo=nu[i+1] if i+1<len(nu) else 0
        for r in range(min(left,nu[i]-lo)+1): rec(i+1,left-r,cur+[nu[i]-r])
    rec(0,k,[]); return t
srt=lambda v:tuple(sorted((x for x in v if x),reverse=True))
@lru_cache(None)
def pc(rho,mu):
    if not rho: return 1
    return sum(pc(rho[1:],srt(mu[:j]+(mu[j]-rho[0],)+mu[j+1:])) for j in range(len(mu)) if mu[j]>=rho[0])
def merged(rows,a):
    s=0;out=[]
    for k in a: out.append(sum(rows[s:s+k])); s+=k
    return srt(out)
def cyc(p):
    seen=set();c=[]
    for i in range(len(p)):
        l=0
        while i not in seen: seen.add(i); i=p[i]; l+=1
        if l:c.append(l)
    return srt(c)
# check the composition formula against permutations
for d in range(1,8):
    for rows in comps(d):
        n=len(rows)
        if n>6: continue
        mu=[0]*n
        for i in range(n-2,-1,-1): mu[i]=mu[i+1]+rows[i+1]-1
        lam=[m+r for m,r in zip(mu,rows)]
        A=Counter()
        for p in it.permutations(range(n)):
            e=[lam[i]-i-mu[p[i]]+p[i] for i in range(n)]
            if min(e)>=0: A[srt(e),cyc(p)]+=1
        assert A==Counter((merged(rows,a),srt(a)) for a in comps(n))
def npos(H):
    w=np.linalg.eigvalsh(np.array(H,float)); s=abs(w).max() or 1
    if min(abs(w))>1e-7*s: return int((w>0).sum())
    M=[[Fr(x) for x in r] for r in H]; pos=0
    while M:
        m=len(M); k=next((i for i in range(m) if M[i][i]),None)
        if k is None:
            z=next(((i,j) for i in range(m) for j in range(m) if M[i][j]),None)
            if z is None: return pos
            i,j=z   # congruence: add row/col j to i
            for t in range(m): M[i][t]+=M[j][t]
            for t in range(m): M[t][i]+=M[t][j]
            continue
        D=M[k][k]; pos+=D>0
        M=[[M[i][j]-M[i][k]*M[k][j]/D for j in range(m) if j!=k] for i in range(m) if i!=k]
    return pos
cache={}
def least(co,n):
    for N in range(2,Nmax+1):
        for b in parts(n-2):
            if len(b)>N: continue
            v=b+(0,)*(N-len(b))
            H=[[co[srt(tuple(v[t]+(t==i)+(t==j) for t in range(N)))] for j in range(N)] for i in range(N)]
            if npos(H)>1: return N,b
    return None
glob={}
for d in range(2,dmax+1):
    best={}
    for rows in comps(d):
        n=len(rows)
        if n<2: continue
        A=Counter((merged(rows,a),srt(a)) for a in comps(n))
        for th in parts(d):
            w=Counter()
            for (m,r),c in A.items(): w[r]+=c*K(th,m)
            co=tuple((mu,sum(c*pc(r,mu) for r,c in w.items())) for mu in parts(n))
            if co not in cache: cache[co]=least(dict(co),n) if any(c for _,c in co) else None
            f=cache[co]
            if f and (n not in best or f[0]<best[n][0]): best[n]=(f[0],f[1],rows,th)
    print("d",d,"least failing N by number of rows n:",best,flush=True)
