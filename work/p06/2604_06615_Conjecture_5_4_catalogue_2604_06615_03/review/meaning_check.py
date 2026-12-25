# Independent check of Conj 5.4's counterexample from the paper's definitions, for n=1..5 variables.
# Schur polys: Jacobi-Trudi det in h_k. Characters: from permutation characters (chi^(2,1)=fix-1). Also tests M-convexity, nonnegativity.
import sympy as sp, itertools
from collections import defaultdict
def mul(f,g):
    r=defaultdict(int)
    for a,x in f.items():
        for b,y in g.items(): r[tuple(map(sum,zip(a,b)))]+=x*y
    return {a:c for a,c in r.items() if c}
def add(f,g,s=1):
    r=defaultdict(int,f)
    for a,c in g.items(): r[a]+=s*c
    return {a:c for a,c in r.items() if c}
def comps(d,n):
    if n==1: yield (d,);return
    for i in range(d+1):
        for t in comps(d-i,n-1): yield (i,)+t
def h(k,n): return {} if k<0 else {a:1 for a in comps(k,n)}
def sgn(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def det_like(M,n,w):
    r={}
    for p in itertools.permutations(range(len(M))):
        c=w(p)
        if not c: continue
        t={(0,)*n:1}
        for i,j in enumerate(p):
            t=mul(t,M[i][j])
            if not t: break
        r=add(r,t,c)
    return r
def schur(l,n): return det_like([[h(l[i]-i+j,n) for j in range(len(l))] for i in range(len(l))],n,sgn)
lam=(3,3,3,3); conj=(4,4,4); k=3
al=[lam[i]-i-1 for i in range(k)]; be=[conj[i]-i-1 for i in range(k)]
print("Frobenius",al,be)
for n in range(1,6):
    H={(a,b):schur((a+1,)+(1,)*b,n) for a in al for b in be}
    G=[[H[a,b] for b in be] for a in al]
    print("n",n,"det==s_lam",det_like(G,n,sgn)==schur(lam,n))
    f=det_like(G,n,lambda p:sum(p[i]==i for i in range(3))-1)
    S=set(f)
    def mconv():
        for a in S:
            for b in S:
                for i in range(n):
                    if a[i]>b[i] and not any(a[j]<b[j] and tuple(a[t]-(t==i)+(t==j) for t in range(n)) in S for j in range(n)): return False
        return True
    print(" terms",len(f),"nonneg",all(c>0 for c in f.values()),"Mconvex",mconv() if n<5 else "skipped")
    bad=[]
    import numpy as np
    for g in comps(10,n):
        if list(g)!=sorted(g,reverse=True): continue
        Q=[[f.get(tuple(g[t]+(t==i)+(t==j) for t in range(n)),0) for j in range(n)] for i in range(n)]
        if sum(np.linalg.eigvalsh(np.array(Q,float))>1e-7)>1:
            pos=sum(1 for r in sp.Poly(sp.Matrix(Q).charpoly().as_expr()).real_roots() if r>0)
            bad.append((g,Q,"exact positive eigenvalues",pos))
    print(" bad derivatives",bad)
    if n>=4:
        P=[a for a in S if list(a)==sorted(a,reverse=True)]
        dom=lambda a,b: all(sum(a[:i])>=sum(b[:i]) for i in range(n+1))
        print(" exponent dominating all others:",[a for a in P if all(dom(a,b) for b in P)])
