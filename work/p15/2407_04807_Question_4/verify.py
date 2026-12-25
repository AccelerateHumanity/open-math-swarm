"""Checks for the write-up (illustration only; the proof does not depend on them).
Psi(m, a) is the recursive upper bound. (1) Psi(m, 0^n) = P(2l) for m = 2l.
(2) Psi is decreasing and supermodular in a. (3) exact maximum over ALL covers for tiny cases.
(4) random lists/partial matchings never exceed Psi(m, a)."""
import itertools, random
from functools import lru_cache
@lru_cache(None)
def Psi(m,a):
    if not a: return 1
    r=a[1:]
    return sum(Psi(m,tuple(y+(y<=s) for y in r)) for s in range(m-a[0]))
def S(n,k): return 1 if n==k==0 else 0 if n==0 or k==0 else k*S(n-1,k)+S(n-1,k-1)
def F(n,m):
    t=0
    for k in range(1,n+1):
        p=S(n,k)
        for i in range(k): p*=m-2*i
        t+=p
    return t
def brute(n,m): return sum(all(f[i]!=f[j]^1 for i in range(n) for j in range(i)) for f in itertools.product(range(m),repeat=n))
for n in range(1,9):
    for m in range(2,13,2): assert Psi(m,(0,)*n)==F(n,m)
for n in range(1,6):
    for m in (2,4,6): assert F(n,m)==brute(n,m)
print("(1) ok")
for m in range(1,6):
    for n in range(1,5):
        for a in itertools.product(range(m),repeat=n):
            up=lambda *I: tuple(x+(i in I) for i,x in enumerate(a))
            for i in range(n):
                assert Psi(m,up(i))<=Psi(m,a)
                for j in range(i): assert Psi(m,up(i,j))+Psi(m,a)>=Psi(m,up(i))+Psi(m,up(j))
print("(2) ok")
def count(lists,mat):
    # mat[i,j] (i<j) dict: colour of i -> conflicting colour of j
    def go(i,f):
        if i==len(lists): return 1
        return sum(go(i+1,f+[c]) for c in lists[i] if all(mat[u,i].get(f[u])!=c for u in range(i)))
    return go(0,[])
def exact(n,m):
    """maximum over all covers, with the matchings at vertex 0 normalised to the identity"""
    ps=[dict(enumerate(p)) for p in itertools.permutations(range(m))]
    E=[e for e in itertools.combinations(range(n),2) if e[0]]
    base={(0,j):ps[0] for j in range(1,n)}
    return max(count([range(m)]*n,{**base,**dict(zip(E,c))}) for c in itertools.product(ps,repeat=len(E)))
for n,m in [(3,2),(4,2),(5,2),(3,3),(4,3),(3,4),(4,4)]:
    e=exact(n,m); print("(3)",n,m,"exact max",e,"Psi",Psi(m,(0,)*n)); assert e<=Psi(m,(0,)*n) and (m%2 or e==F(n,m))
random.seed(1); tight=0
for _ in range(20000):
    n=random.randint(2,5); m=random.randint(1,6); D=[random.sample(range(m),random.randint(0,m)) for _ in range(n)]
    L=[[c for c in range(m) if c not in d] for d in D]; mat={}
    for e in itertools.combinations(range(n),2): mat[e]=dict(enumerate(random.sample(range(m),m)))
    c=count(L,mat); b=Psi(m,tuple(map(len,D))); assert c<=b; tight+=c==b
print("(4) ok, equality in",tight)
