# test Koizumi-Liu 7.1(1),(2): value at zeta (order 2n for odd rank, n for even) of N = sum_{X != 0} c_X Mag0(A_X)
import itertools,random,sys
from functools import lru_cache
import numpy as np
from sympy import isprime
def rk(vs):
    return np.linalg.matrix_rank(np.array(vs)) if len(vs) else 0
def flats(V,r):
    n=len(V); F=[{frozenset()}]
    A=np.array(V)
    for k in range(1,r+1):
        S=set()
        for f in F[-1]:
            rest=set(range(n))-f
            while rest:
                i=min(rest); B=A[sorted(f)+[i]]; g=set(f)
                # closure via orth complement (float ok small ints)
                u,s,vt=np.linalg.svd(B); q=int((s>1e-9).sum()); N=vt[q:]
                cl=np.where(np.abs(A@N.T).max(axis=1)<1e-7)[0] if len(N) else np.arange(n)
                g=frozenset(int(x) for x in cl); S.add(g); rest-=g
        F.append(S)
    return F
def analyze(V):
    r=int(rk(V)); n=len(V); F=flats(V,r)
    L=[(f,k) for k,S in enumerate(F) for f in S]
    up={f:[g for g,_ in L if f<=g] for f,_ in L}
    # chambers count of localization A_X and restriction A^X : c^X = sum_{Y>=X} |mu(X,Y)|
    rank=dict(L)
    mu={}
    for f,_ in L:
        m={f:1}
        for g in sorted(up[f],key=lambda g:rank[g]):
            if g!=f: m[g]=-sum(m[h] for h in up[f] if h<g and h in m)
        mu[f]=m
    cc={(f,Z):sum(abs(mu[f][g]) for g in up[f] if g<=Z) for f,_ in L for Z in up[f]}
    top=frozenset(range(n)); m=2*n if r%2 else n
    res=[]
    p=10**6*m+1
    cnt=0
    while cnt<2:
        while not isprime(p): p+=m
        # primitive m-th root
        g=2
        while True:
            z=pow(g,(p-1)//m,p)
            if all(pow(z,d,p)!=1 for d in range(1,m) if m%d==0): break
            g+=1
        M0={}; pole=False
        for Z,k in L:
            if Z==top: break
            s=sum(cc[f,Z]*M0[f] for f in M0 if f<Z)
            if not Z: s=0; M0[Z]=1; continue
            sg=(-1)**k*pow(z,len(Z),p)%p   # Mag0=sg*Mag ; Mag=s+Mag0 -> Mag=s/(1-sg)
            if (1-sg)%p==0: pole=True;break
            M0[Z]=sg*s*pow(1-sg,-1,p)%p
        if pole: return r,n,'pole',L
        N=sum(cc[f,top]*M0[f] for f in M0 if f!=top)%p
        res.append(N); cnt+=1; p+=m
    return r,n,('ZERO' if all(x==0 for x in res) else 'nz'),L
def irreducible(V):
    # matroid connected: via fundamental graph from rref
    from sympy import Matrix
    R,piv=Matrix(V).T.rref(); n=len(V); adj={i:set() for i in range(n)}
    for i,pc in enumerate(piv):
        for j in range(n):
            if j!=pc and R[i,j]!=0: adj[pc].add(j);adj[j].add(pc)
    s={0};st=[0]
    while st:
        a=st.pop()
        for b in adj[a]-s: s.add(b);st.append(b)
    return len(s)==n
if __name__=="__main__":
    e=lambda *a:a
    g4=[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]
    print("B3",analyze([(1,0,0),(0,1,0),(0,0,1)]+[(1,s,0) for s in(1,-1)]+[(1,0,s) for s in(1,-1)]+[(0,1,s) for s in(1,-1)])[:3])
    print("generic4 r3",analyze(g4)[:3])
    print("generic4 x A1",analyze([v+(0,) for v in g4]+[(0,0,0,1)])[:3])
    print("generic4 x A1^2",analyze([v+(0,0) for v in g4]+[(0,0,0,1,0),(0,0,0,0,1)])[:3])
    print("generic4 x A2",analyze([v+(0,0) for v in g4]+[(0,0,0,1,0),(0,0,0,0,1),(0,0,0,1,1)])[:3])
    random.seed(int(sys.argv[1])); import time; t0=time.time(); from collections import Counter; C=Counter(); seen=set()
    while time.time()-t0<float(sys.argv[2]):
        d=random.choice([3,3,4,4,4,5]); U=[v for v in itertools.product((-1,0,1),repeat=d) if any(v) and next(x for x in v if x)>0]
        n=random.randint(d+1,{3:12,4:11,5:9}[d]); V=random.sample(U,n) 
        if rk(V)<d: continue
        irr=irreducible(V); r,n,s,L=analyze(V); C[d,n,irr,s]+=1
        if irr and s=='ZERO':
            inv=(d,n,tuple(sorted(Counter((k,len(f)) for f,k in L).items())))
            if inv not in seen: seen.add(inv); print("IRR ZERO",d,n,V,inv[2],flush=True)
    for k in sorted(C): print(k,C[k])
