"""Independent check of each step of the proof of Conjecture 54 (arXiv:2509.15386).
UPPER: for each size vector n, enumerate ALL multisets of traces (sets of parts met by a class) that come
from gc-partitions (part i is met by at most n_i classes; surplus vertices can join a class already meeting
their part). For each one build the star forest by the induction of the Lean lemma exists_star, choose missed
parts at random, and assert every inequality of the proof, and that the maximum equals the formula.
LOWER: build the explicit labelling and test it against the literal definitions (adjacency in G and complement)."""
import random, itertools
random.seed(1)
def F(n,t): return t+sum(n[i]-t+1 for i in range(t))
def adm(n): return [t for t in range(1,len(n)+1) if t<=n[-1]]
def star(tr, full):
    N=len(tr); R=lambda a,b: tr[a]|tr[b]==full
    f={}
    while len(f)<N:
        v=random.choice([x for x in range(N) if x not in f])
        w=random.choice([x for x in range(N) if R(v,x)])
        assert w!=v
        if w not in f: f[w]=w
        elif f[w]!=w:
            c=f[w]
            if not any(b not in (c,w) and f[b]==c for b in f): f[c]=w
            f[w]=w
        f[v]=w
        for a in f:
            assert f[a] in f and f[f[a]]==f[a] and (f[a]==a or R(a,f[a]))
            assert f[a]!=a or any(b!=a and f[b]==a for b in f)
    return f
def steps(tr,n,m,full):
    f=star(tr,full); N=len(tr); C=[a for a in range(N) if f[a]==a]; L=[a for a in range(N) if f[a]!=a]; t=len(C)
    p={c:random.choice([i for i in range(m) if not tr[c]>>i&1]) for c in C}
    assert t<=n[-1] and all(tr[b]>>p[f[b]]&1 for b in L)
    J=set(p.values()); q=len(J)
    for j in J:
        assert sum(p[f[b]]==j for b in L)+t<=n[j]+sum(p[c]==j for c in C)
    assert N<=(2-q)*t+sum(n[j] for j in J)<=(2-q)*t+sum(n[:q])
    s=q if q>=2 else (1 if t==1 else 2)
    assert s in adm(n) and (2-q)*t+sum(n[:q])<=F(n,s)
def upper(n):
    m=len(n); full=(1<<m)-1; T=list(range(1,full)); cap=list(n); best=cnt=0; tr=[]
    def rec(k):
        nonlocal best,cnt
        if k==len(T):
            S=set(tr)
            if tr and all(any(a|b==full for b in S) for a in S):
                cnt+=1; best=max(best,len(tr)); steps(tr,n,m,full)
            return
        rec(k+1); used=0; P=[i for i in range(m) if T[k]>>i&1]
        while all(cap[i]>0 for i in P):
            for i in P: cap[i]-=1
            tr.append(T[k]); used+=1; rec(k+1)
        for _ in range(used): tr.pop()
        for i in P: cap[i]+=used
    rec(0); assert best==max(F(n,t) for t in adm(n)),(n,best); return cnt
def lower(n,t):
    m=len(n); V=[(i,a) for i in range(m) for a in range(n[i])]; cl={}
    for i,a in V:
        cl.setdefault(('s',i,a) if i<t and (a==i or a>=t) else ('H',a if a<t else 0),set()).add((i,a))
    def g(S): return all(v in S or (any(u[0]!=v[0] for u in S) and any(u!=v and u[0]==v[0] for u in S)) for v in V)
    c=list(cl.values()); assert len(c)==F(n,t)
    assert all(not g(A) for A in c) and all(any(A is not B and g(A|B) for B in c) for A in c)
tot=k=l=0
for m,N in ((2,7),(3,5),(4,2),(5,1)):
    for n in itertools.combinations_with_replacement(range(N,0,-1),m): tot+=upper(n); k+=1
    print("upper",m,N,k,tot,flush=True)
for n in ((3,3,3,2),(3,3,3,3)):
    tot+=upper(n); k+=1; print("upper",n,k,tot,flush=True)
for m,N in ((2,6),(3,6),(4,5),(5,5)):
    for n in itertools.combinations_with_replacement(range(N,0,-1),m):
        for t in adm(n): lower(n,t); l+=1
print("size vectors",k,"trace multisets",tot,"constructions",l,"all ok")
