# Independent recheck (review, part PROOF) of the key facts behind the K_n / even fold number theorem.
import itertools, random
from functools import lru_cache
from itertools import product, permutations
@lru_cache(None)
def Psi(m,a):
    if not a: return 1
    return sum(Psi(m,tuple(x+(x<=s) for x in a[1:])) for s in range(max(0,m-a[0])))
def signed(n,l):
    # count maps to {+-1..+-l} with f(u) != -f(v): sets of used values contain no {c,-c}, and any repeats
    # are allowed because c != -c.  Direct enumeration.
    K=[c for c in range(-l,l+1) if c]
    return sum(all(f[i]!=-f[j] for i in range(n) for j in range(i)) for f in product(K,repeat=n))
def count(n,m,s,D):
    # s[i][j] permutation tuple for i<j
    def rec(k,f):
        if k==n: return 1
        bad=set(D[k])|{s[i][k][f[i]] for i in range(k)}
        return sum(rec(k+1,f+[c]) for c in range(m) if c not in bad)
    return rec(0,[])
for n in range(1,7):
    for l in range(1,4 if n>4 else 5):
        assert signed(n,l)==Psi(2*l,(0,)*n),(n,l)
print("Psi(0)=P_SG ok, n<=6")
# full maxima straight from the definition; gauge: matchings at vertex 0 are the identity
def maxi(n,m):
    P=list(permutations(range(m))); I=tuple(range(m)); best=0
    pairs=[(i,j) for i in range(1,n) for j in range(i+1,n)]
    for ch in product(P,repeat=len(pairs)):
        s=[[I]*n for _ in range(n)]
        for (i,j),p in zip(pairs,ch): s[i][j]=p
        best=max(best,count(n,m,s,[()]*n))
    return best
for n,m in [(1,2),(2,2),(3,2),(4,2),(5,2),(2,4),(3,4),(4,4)]:
    v=maxi(n,m); print("max over all covers",n,m,v,"Psi",Psi(m,(0,)*n),"P_SG",signed(n,m//2)); assert v==signed(n,m//2)
# monotone + supermodular
for n in range(1,4):
    for m in range(1,6):
        R=list(product(range(m+2),repeat=n))
        for a in R:
            for b in R:
                mx=tuple(map(max,a,b)); mn=tuple(map(min,a,b))
                assert Psi(m,a)+Psi(m,b)<=Psi(m,mx)+Psi(m,mn)
                if mn==a: assert Psi(m,b)<=Psi(m,a)
print("Psi antitone, supermodular ok")
rng=random.Random(5)
for _ in range(20000):
    n=rng.randint(1,5); m=rng.randint(1,6)
    s=[[tuple(rng.sample(range(m),m)) for _ in range(n)] for _ in range(n)]
    D=[rng.sample(range(m),rng.randint(0,m)) if rng.random()<.6 else [] for _ in range(n)]
    assert count(n,m,s,D)<=Psi(m,tuple(map(len,D)))
print("bound with deletions ok on random covers")
for l in range(1,4):
    m=2*l; t=tuple(m-1-x for x in range(m))
    for n in range(0,5):
        for r in range(m+1):
            for E in itertools.combinations(range(m),r):
                if all(t[x] not in E for x in E):
                    assert count(n,m,[[t]*n]*n,[E]*n)==Psi(m,(r,)*n)
print("equality for involution cover with deletions ok")
# rearrangement lemma for h = Psi(a+1_J), arbitrary families meeting the lower bounds
for _ in range(5000):
    n=rng.randint(1,4); m=rng.randint(1,5); a=[rng.randint(0,m) for _ in range(n)]; b=rng.randint(0,m)
    J=[set() for _ in range(b)]
    for j in range(n):
        for x in rng.sample(range(b),rng.randint(max(0,b-a[j]),b)): J[x].add(j)
    h=lambda S:Psi(m,tuple(a[j]+(j in S) for j in range(n)))
    assert sum(h(S) for S in J)<=sum(h({j for j in range(n) if a[j]<=s}) for s in range(b))
print("rearrangement ok"); print("odd case (4,5): Psi =",Psi(5,(0,)*4))
