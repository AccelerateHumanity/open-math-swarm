"""Referee's independent check. Hom generating polynomials: forest components by a
rooted-tree transfer DP, other components by assigning vertices one at a time.
Polynomials are dicts {packed exponent int: count}, 5 bits per target vertex."""
import sys, itertools
from collections import Counter
from math import factorial
from fractions import Fraction
def parts(n,m):
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def mul(a,b):
    if len(a)>len(b): a,b=b,a
    r={}
    for x,c in a.items():
        for y,d in b.items(): r[x+y]=r.get(x+y,0)+c*d
    return r
def add(ps):
    r={}
    for p in ps:
        for x,c in p.items(): r[x]=r.get(x,0)+c
    return r
def homs(n,GE,k,HE):
    adj=[set() for _ in range(n)]
    for a,b in GE: assert a!=b and 0<=a<n and 0<=b<n; adj[a].add(b); adj[b].add(a)
    N=[set() for _ in range(k)]
    for a,b in HE: assert 0<=a<k and 0<=b<k; N[a].add(b); N[b].add(a)
    X=[1<<(5*h) for h in range(k)]
    tot={0:1}; seen=set()
    for s in range(n):
        if s in seen: continue
        comp=[s]; seen.add(s)
        for v in comp:
            for w in adj[v]:
                if w not in seen: seen.add(w); comp.append(w)
        if sum(len(adj[v]) for v in comp)//2==len(comp)-1:
            def up(v,par):
                P=[{X[h]:1} for h in range(k)]
                for c in adj[v]:
                    if c!=par:
                        Q=up(c,v)
                        P=[mul(P[h],add(Q[j] for j in N[h])) for h in range(k)]
                return P
            tot=mul(tot,add(up(s,None)))
        else:
            maps=[()]
            for i,v in enumerate(comp):
                nb=[j for j in range(i) if comp[j] in adj[v]]
                maps=[f+(h,) for f in maps for h in range(k) if all(f[j] in N[h] for j in nb)]
            tot=mul(tot,Counter(sum(X[h] for h in f) for f in maps))
    d=Counter()
    for x,c in tot.items():
        t=[]
        while x: t.append(x&31); x>>=5
        d[tuple(sorted((e for e in t if e),reverse=True))]+=c
    return d
def scale(l,N):
    if len(l)>N: return 0
    r=factorial(N-len(l))
    for c in Counter(l).values(): r*=factorial(c)
    return r
def det_rank(M):
    M=[[Fraction(x) for x in r] for r in M]; rk=0; det=Fraction(1)
    for j in range(len(M[0])):
        p=next((i for i in range(rk,len(M)) if M[i][j]),None)
        if p is None: det=0; continue
        if p!=rk: M[p],M[rk]=M[rk],M[p]; det=-det
        det*=M[rk][j]
        for i in range(rk+1,len(M)):
            if M[i][j]:
                t=M[i][j]/M[rk][j]; M[i]=[a-t*b for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk,det
def run(n,GE,Hs,verbose=True):
    P=sorted(parts(n,n),key=len); M=[]
    for k,HE in Hs:
        d=homs(n,GE,k,HE); M.append([d[l]*scale(l,k) for l in P])
    return P,M
def direct(n,GE,k,HE):
    """X_G^H straight from the definition: coefficient of x^lambda over all labellings."""
    A={(a,b) for a,b in HE}|{(b,a) for a,b in HE}; r=Counter()
    for f in itertools.product(range(k),repeat=n):
        if all((f[a],f[b]) in A for a,b in GE):
            for phi in itertools.permutations(range(k)):
                e=[0]*k
                for h in f: e[phi[h]]+=1
                if all(e[i]>=e[i+1] for i in range(k-1)): r[tuple(x for x in e if x)]+=1
    return r
# paper examples
ex4=(4,[(0,1),(1,2)],[(1,[(0,0)]),(2,[(0,0)]),(2,[(0,1)]),(3,[(0,0),(0,1)]),(4,[(0,1),(1,2)])])
ex5=(5,[(0,1),(1,2),(2,3),(3,0)],[(1,[(0,0)]),(2,[(0,0)]),(2,[(0,1)]),(3,[(0,1)]),(3,[(0,0),(0,1)]),(4,[(0,1),(1,2)]),(5,[(0,1),(1,2),(2,3),(3,0)])])
for n,G,Hs in (ex4,ex5):
    P,M=run(n,G,Hs)
    for (k,HE),r in zip(Hs,M):
        d=direct(n,G,k,HE); assert [d[l] for l in P]==r
    print("paper example n=%d rank %d of %d; padded to n vertices: %d"%(n,det_rank(M)[0],len(P),det_rank(run(n,G,[(n,h) for k,h in Hs])[1])[0]))
t=iter(map(int,open(sys.argv[1]).read().split())); T=next(t)
for _ in range(T):
    n=next(t);e=next(t);G=[(next(t),next(t)) for _ in range(e)];Hs=[]
    for _ in range(next(t)):
        k=next(t);e=next(t);Hs.append((k,[(next(t),next(t)) for _ in range(e)]))
    P,M=run(n,G,Hs); rk,det=det_rank(M)
    ks=Counter(k for k,_ in Hs); ls=Counter(map(len,P))
    tri=all(M[i][j]==0 for i,(k,_) in enumerate(Hs) for j,l in enumerate(P) if len(l)>k)
    print("n=%d p(n)=%d #H=%d |V(H)| %d..%d rank/Q=%d det!=0:%s  H-count per k = partitions per length: %s, triangular: %s; length-2 rank %d"%(n,len(P),len(Hs),min(ks),max(ks),rk,det!=0,ks==ls,tri,det_rank([[r[j] for j,l in enumerate(P) if len(l)==2] for r in M])[0]),flush=True)
print("tokens left:",len(list(t)))
