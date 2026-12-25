"""Numerical check of the main theorem and of the key lemma (random points mod a prime).
Main theorem: 4*Delta<m, n*Delta<m^2, 2m<n  ==>  complement of F is generically (n-1-2m)-rigid.
Key lemma: for random m x n matrices Y,Z the tensors y_u (x) z_v, uv an arc of F, are independent.
Also reports the true rig(complement F), computed as a rank of the rigidity matrix, for comparison."""
import numpy as np, random, itertools, math
P=2147483629 if False else 32749
def rank(M):
    M=np.array(M,dtype=np.int64)%P; r=0; R,C=M.shape
    for c in range(C):
        if r==R: break
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]; M[[r,i]]=M[[i,r]]; M[r]=M[r]*pow(int(M[r,c]),P-2,P)%P
        o=M[r+1:,c].copy(); M[r+1:]=(M[r+1:]-np.outer(o,M[r]))%P; r+=1
    return r
rng=np.random.default_rng(1)
def rigid(n,F,d):
    E=[e for e in itertools.combinations(range(n),2) if e not in F]
    p=rng.integers(0,P,(n,d)); M=np.zeros((len(E),d*n),dtype=np.int64)
    for k,(u,v) in enumerate(E):
        M[k,d*u:d*u+d]=p[u]-p[v]; M[k,d*v:d*v+d]=p[v]-p[u]
    return rank(M)==d*n-d*(d+1)//2
def indep(n,F,m):
    A=list(F)+[(v,u) for u,v in F]; Y=rng.integers(0,P,(n,m)); Z=rng.integers(0,P,(n,m))
    T=np.array([np.outer(Y[u],Z[v]).ravel()%P for u,v in A]); return rank(T)==len(A)
def union(b,k,n): return {(i*k+a,i*k+c) for i in range(n//k) for a,c in b}
def fams(n):
    for k in (2,3,4,5): yield f'K{k}s',k-1,union(list(itertools.combinations(range(k),2)),k,n)
    for k in (2,3): yield f'K{k},{k}s',k,union([(a,k+c) for a in range(k) for c in range(k)],2*k,n)
    import networkx as nx
    for D in (1,2,3): 
        if n*D%2==0: yield f'rand{D}reg',D,{tuple(sorted(e)) for e in nx.random_regular_graph(D,n,seed=3).edges()}
if __name__=='__main__':
    for n in (12,18,24):
        for name,D,F in fams(n):
            m=max(4*D+1,math.isqrt(n*D)+1); t=''
            if 2*m<n: t=f'theorem m={m}: lemma {indep(n,F,m)}, ({n-1-2*m})-rigid {rigid(n,F,n-1-2*m)}'; assert indep(n,F,m) and rigid(n,F,n-1-2*m)
            mm=next(k for k in range(1,n+1) if indep(n,F,k)); dd=n-1-2*mm
            if dd>=1: assert rigid(n,F,dd)   # the implication lemma => rigidity, at the smallest m that works
            print(n,name,'least m with independent tensors',mm,'=> d',dd,'true rig',max(d for d in range(1,n) if rigid(n,F,d)) if n<20 else '-',t,flush=True)
