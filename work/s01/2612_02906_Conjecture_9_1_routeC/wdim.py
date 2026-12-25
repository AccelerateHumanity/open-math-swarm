"""dim of W_m = C[S_N](e_p (x) e_q) by random orbit points, projected to random coordinates (mod p). m=3 full; m=4 through weight spaces."""
import numpy as np, itertools, random, sys
P=2147483629 if False else 32749
def cells(m): return [(r,c) for r in range(1,m+1) for c in range(1,m+2-r)]
def specht(m):
    # matrices of S^rho in standard polytabloid basis via tabloid coordinates
    N=m*(m+1)//2
    return N
def rank(M):
    M=M.copy()%P; r=0
    for c in range(M.shape[1]):
        piv=np.nonzero(M[r:,c])[0]
        if len(piv)==0: continue
        i=piv[0]+r
        if i!=r: M[[r,i]]=M[[i,r]]
        M[r]=M[r]*pow(int(M[r,c]),P-2,P)%P
        o=np.nonzero(M[:,c])[0]; o=o[o!=r]
        M[o]=(M[o]-np.outer(M[o,c],M[r]))%P
        r+=1
        if r==M.shape[0]: break
    return r
m=3;N=6
cs=cells(m)
# entries numbered so that row r has fixed set; p position (r,cp), q position (r, m+2-r-cp)
ent={x:i for i,x in enumerate(cs)}
rowlen=[3,2,1]
def poly(cols):
    """cols: list of columns (lists top->bottom) -> dict tabloid (row of each entry)->coef"""
    d={}
    for perms in itertools.product(*[list(itertools.permutations(range(len(c)))) for c in cols]):
        s=1;t=[0]*N
        for c,pr in zip(cols,perms):
            inv=sum(1 for a in range(len(pr)) for b in range(a) if pr[b]>pr[a])
            s*=(-1)**inv
            for i,j in enumerate(pr): t[c[j]]=i
        t=tuple(t); d[t]=d.get(t,0)+s
    return d
pc=[[ent[(r,c)] for r in range(1,m+2-c)] for c in range(1,m+1)]
qc=[[ent[(r,m+2-r-c)] for r in range(1,m+2-c)] for c in range(1,m+1)]
ep=poly(pc);eq=poly(qc)
tabs={t:i for i,t in enumerate(sorted(set(itertools.permutations([0,0,0,1,1,2]))))}
def vec(d,g):
    v=np.zeros(len(tabs),dtype=np.int64)
    for t,c in d.items():
        u=[0]*N
        for x in range(N): u[g[x]]=t[x]
        v[tabs[tuple(u)]]+=c
    return v
rng=np.random.default_rng(1)
A=[(vec(ep,g),vec(eq,g)) for g in itertools.permutations(range(N))]
E=np.array([a for a,b in A]); print("dim S",rank(E))
M=np.array([np.outer(a,b).ravel()[::1] for a,b in A])
R=rng.integers(0,P,(M.shape[1],300))
print("dim W3",rank((M%P)@R%P if True else M))
