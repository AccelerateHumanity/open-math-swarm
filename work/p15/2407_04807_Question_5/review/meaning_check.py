"""Literal evaluation of the Lean definitions (cover graph H, lists L, edgesBetween, independent
transversals) on K_n for small m, compared with Theorem 3 of arXiv:2407.04807 (n=4)."""
import itertools as I
def build(n,m,s):               # H as a set of 2-element frozensets on W = {0..n*m-1}, L v = block v
    H=set()
    for (i,j),p in s.items():
        for x in range(m): H.add(frozenset((i*m+x,j*m+p[x])))
    return H,[set(range(v*m,v*m+m)) for v in range(n)]
def valid(n,m,H,L):             # partition, matching, edges, IsFold, IsFull
    W=range(n*m); A=lambda a,b: frozenset((a,b)) in H and a!=b
    if any(sum(w in l for l in L)!=1 for w in W): return False
    if any(len(l)!=m for l in L): return False
    pairs=[(u,v) for u in range(n) for v in range(n) if u!=v]
    for u,v in pairs:
        if any(sum(A(a,b) for b in L[v])>1 for a in L[u]): return False
        if len({frozenset((a,b)) for a in L[u] for b in L[v] if A(a,b)})!=m: return False
    return all(any((a in L[u] and b in L[v]) for u,v in pairs for a,b in (tuple(e),tuple(e)[::-1])) for e in H)
def ncol(n,m,H,L):              # subsets T of W with exactly one element in each list, independent
    c=0
    for r in range(n*m+1):
        for T in I.combinations(range(n*m),r):
            if all(len(l.intersection(T))==1 for l in L) and not any(frozenset(e) in H for e in I.combinations(T,2)): c+=1
    return c
def fast(n,m,s):
    return sum(all(f[j]!=p[f[i]] for (i,j),p in s.items()) for f in I.product(range(m),repeat=n))
def dual(n,m,check):
    E=list(I.combinations(range(n),2)); tree=[(0,j) for j in range(1,n)]; rest=[e for e in E if e not in tree]
    P=list(I.permutations(range(m))); best=-1; k=0
    for t in I.product(P,repeat=len(rest)):   # renaming colours makes the star at 0 the identity
        s={e:tuple(range(m)) for e in tree}; s.update(zip(rest,t)); c=fast(n,m,s); best=max(best,c)
        if k<check or c==best and k<5*check:
            H,L=build(n,m,s); assert valid(n,m,H,L) and ncol(n,m,H,L)==c
        k+=1
    return best
th3=lambda m:m**4-6*m**3+15*m*m-13*m-(3 if m%2 else 0)
for m in (2,3): print("n=4 m=%d dual=%d Theorem3=%d"%(m,dual(4,m,8 if m==2 else 4),th3(m)))
S=lambda n,k:1 if n==k==0 else 0 if n*k==0 else k*S(n-1,k)+S(n-1,k-1)
def F(n,m):
    t=0
    for k in range(1,n+1):
        p=S(n,k)
        for i in range(k): p*=m-2*i
        t+=p
    return t
print("n=5 m=2 dual=%d F=%d"%(dual(5,2,0),F(5,2)))
print("n=5 m=3 dual=%d F=%d"%(dual(5,3,0),F(5,3)))
for n in (4,5,6):
    for t in (1,2,3):
        K=[x for x in range(-t,t+1) if x]
        assert F(n,2*t)==sum(all(a!=-b for a,b in I.combinations(f,2)) for f in I.product(K,repeat=n))
print("F(n,2t) = balanced signed-graph count P_SG(2t), n=4,5,6, t<=3")
