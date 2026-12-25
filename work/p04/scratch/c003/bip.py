# exact lambda_min for G = K_{a,b} weight 1 + x*clique(A) + y*clique(B); LR rule. test 2/3 for all dominating pairs
import sys, numpy as np
from functools import lru_cache
from collections import defaultdict
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield (k,)+p
def ct(p): return sum(k*(k-1)//2-i*k for i,k in enumerate(p))
def lr_support(al,be):
    # add horizontal strips of size be[i]; lattice condition tracked by count matrix rows: c[r][i]
    # state: (shape, last strip per row, ) using LR: word condition on strips i-1,i
    out=set()
    L=len(al)+len(be); al=tuple(al)+(0,)*(L-len(al))
    st={(al,None)}
    for i,k in enumerate(be):
        new=set()
        for sh,prev in st:
            def rec(r,left,cur,strip,sumprev,sumcur):
                if r==L:
                    if left==0: new.add((tuple(cur),tuple(strip)))
                    return
                mx=left if r==0 else min(left,sh[r-1]-sh[r])
                if prev is not None: mx=min(mx,sumprev-sumcur)   # i's in rows<=r  <= (i-1)'s in rows<r
                for t in range(mx+1):
                    rec(r+1,left-t,cur+[sh[r]+t],strip+[t],sumprev+(prev[r] if prev else 0),sumcur+t)
            rec(0,k,[],[],0,0)
        st=new
    return {tuple(x for x in s if x) for s,_ in st}
def run(n):
    P=list(parts(n)); ix={p:i for i,p in enumerate(P)}
    cs=np.array([np.cumsum(list(p)+[0]*(n-len(p))) for p in P])
    D=(cs[:,None,:]>=cs[None,:,:]).all(2); D[ix[(n,)]]=False; np.fill_diagonal(D,False)
    best=[]
    for a in range(1,n//2+1):
        b=n-a; rows=defaultdict(set)
        for al in parts(a):
            for be in parts(b):
                u,v=(al,be) if len(be)>len(al) else (be,al)
                for nu in lr_support(v,u): rows[ix[nu]].add((ct(al),ct(be)))
        gx=[0,.05,.2,.5,1,2,5]
        for x in (gx if a>1 else [0]):
            for y in gx:
                lam=np.array([min(a*b-ct(P[i])+A+B+x*(a*(a-1)/2-A)+y*(b*(b-1)/2-B) for A,B in rows[i]) for i in range(len(P))])
                R=np.where(D,lam[None,:]/np.maximum(lam[:,None],1e-12),9)
                s,t=np.unravel_index(R.argmin(),R.shape); best.append((round(float(R[s,t]),6),a,b,x,y,P[s],P[t]))
    best.sort(key=lambda z:z[0]); print(n,best[:4],flush=True)
for n in range(4,int(sys.argv[1])+1): run(n)
