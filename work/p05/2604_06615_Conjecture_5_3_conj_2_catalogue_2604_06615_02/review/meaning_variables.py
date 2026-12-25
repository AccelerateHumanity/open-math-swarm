"""For every border strip with d<=10 boxes, every theta |- d and every number N<=16 of variables: does N(E^theta) fail the
eigenvalue condition of Lorentzian?  Uses Prop. 3.2 of the paper: E^theta = sum_alpha K_{theta,(lambda-mu)|alpha} p_alpha
(E depends only on theta and the row lengths gamma).  First, for d=5 columns, E is recomputed from the definition.
Hits are found with floats; for each n the least N is re-checked exactly (rational LDL inertia)."""
import numpy as np, sys
from functools import lru_cache
from fractions import Fraction
from collections import defaultdict
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield (k,)+p
def comps(n):
    if n==0: yield (); return
    for k in range(1,n+1):
        for c in comps(n-k): yield (k,)+c
srt=lambda c: tuple(sorted((x for x in c if x),reverse=True))
@lru_cache(None)
def kostka(th,mu):          # remove horizontal strips of size mu[-1]
    if not mu: return int(not th)
    out=0
    def rec(i,left,cur):
        nonlocal out
        if i==len(th):
            if left==0: out+=kostka(srt(cur),mu[:-1])
            return
        nxt=th[i+1] if i+1<len(th) else 0
        for r in range(min(left,th[i]-nxt)+1): rec(i+1,left-r,cur+(th[i]-r,))
    rec(0,mu[-1],()); return out
@lru_cache(None)
def pc(rho,mu):             # coefficient of y^mu in p_rho
    if not rho: return int(not mu)
    return sum(pc(rho[1:],srt(mu[:j]+(mu[j]-rho[0],)+mu[j+1:])) for j in range(len(mu)) if mu[j]>=rho[0])
def Es(gam):
    n=len(gam); d=sum(gam); w=defaultdict(lambda: defaultdict(int))
    for a in comps(n):
        i=0; g=[]
        for k in a: g.append(sum(gam[i:i+k])); i+=k
        w[srt(g)][srt(a)]+=1
    for th in parts(d):
        c={mu:sum(kostka(th,g)*sum(m*pc(r,mu) for r,m in w[g].items()) for g in w) for mu in parts(n)}
        yield th,c
def mat(c,be,N):
    b=list(be)+[0]*(N-len(be)); M=[[0]*N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            v=b[:]; v[i]+=1; v[j]+=1; M[i][j]=c[srt(v)]
    return M
def npos_exact(M):          # Sylvester inertia over Q with symmetric pivoting
    M=[[Fraction(x) for x in r] for r in M]; pos=0
    while M:
        n=len(M); p=next((i for i in range(n) if M[i][i]!=0),None)
        if p is None:
            ij=next(((i,j) for i in range(n) for j in range(n) if M[i][j]!=0),None)
            if ij is None: break
            i,j=ij
            for k in range(n): M[i][k]+=M[j][k]
            for k in range(n): M[k][i]+=M[k][j]
            p=i
        d=M[p][p]; pos+=d>0
        M=[[M[i][j]-M[i][p]*M[p][j]/d for j in range(n) if j!=p] for i in range(n) if i!=p]
    return pos
best={}; cnt=defaultdict(int); tot=0; fail_eq_d=defaultdict(int); fail_eq_n=defaultdict(int)
for d in range(1,11):
    seen={}
    for gam in comps(d):
        n=len(gam)
        for th,c in Es(gam):
            if n<2 or not any(c.values()): continue
            assert min(c.values())>=0
            tot+=1; key=(n,tuple(c.values()))
            if key not in seen:
                r=None
                for N in range(2,17):
                    for be in parts(n-2):
                        if len(be)>N: continue
                        e=np.linalg.eigvalsh(np.array(mat(c,be,N),float))
                        if e[-2]>1e-7*e[-1]: r=(N,be); break
                    if r: break
                seen[key]=r
            r=seen[key]
            if r:
                N,be=r
                cnt[(d,N)]+=1
                fail_eq_d[d]+=N<=d; fail_eq_n[d]+=N<=n
                if n not in best or N<best[n][0]:
                    assert npos_exact(mat(c,be,N))>=2
                    best[n]=(N,be,gam,th)
    print("d",d,"least failing N -> number of (strip,theta):",{k[1]:v for k,v in sorted(cnt.items()) if k[0]==d},"| failing at N=d:",fail_eq_d[d]," at N=n:",fail_eq_n[d],flush=True)
print("pairs with E nonzero, n>=2:",tot)
for n in sorted(best): print("rows",n,"least N, beta, row lengths, theta:",best[n])
c=dict(Es((1,)*5))[(5,)]; print("E^(5) of (1^5):",c)
print("N=15, beta=(3): exact number of positive eigenvalues",npos_exact(mat(c,(3,),15)),"; N=14:",npos_exact(mat(c,(3,),14)))
c=dict(Es((1,)*10))[(10,)]; print("(1^10), theta=(10), beta=(8): N=10:",npos_exact(mat(c,(8,),10)),"N=9:",npos_exact(mat(c,(8,),9)))
