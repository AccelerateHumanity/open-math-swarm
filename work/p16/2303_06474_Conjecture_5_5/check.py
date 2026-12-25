# Brute-force check of Conjecture 5.5 (and of the ultrametric lemma) on random small sets.
import itertools, math, random
from functools import reduce, lru_cache
def g(xs): return reduce(math.gcd, xs, 0)
def l(xs): return reduce(lambda a,b: a*b//math.gcd(a,b), xs, 1)
def inS(x, gens):
    gens=sorted(gens); m=x
    reach=[False]*(m+1); reach[0]=True
    for i in range(1,m+1):
        reach[i]=any(i>=a and reach[i-a] for a in gens)
    return reach[x]
def good(A):  # set form of universal freeness
    A=list(A)
    for a in A:
        rest=[b for b in A if b!=a]
        for r in range(1,len(rest)+1):
            for T in itertools.combinations(rest,r):
                if not inS(l([a,g(T)]), T): return False
    return True
def uf_lists(A):
    for p in itertools.permutations(A):
        for i in range(len(p)-1):
            T=p[i+1:]
            if not inS(l([p[i],g(T)]),T): return False
    return True
def mingen(A):
    return 0 not in A and g(A)==1 and all(not inS(a,[b for b in A if b!=a]) for a in A)
def rhs(A):
    A=list(A); n=len(A); L=l(A)
    for mask in range(1,2**n-1):
        B=[A[i] for i in range(n) if mask>>i&1]; C=[A[i] for i in range(n) if not mask>>i&1]
        gB,gC=g(B),g(C)
        if l([gB,gC])!=L: continue
        Bn=[b//gB for b in B]; Cn=[c//gC for c in C]
        if mingen(Bn) and mingen(Cn) and good(Bn) and good(Cn): return True
    return False
random.seed(1)
cnt=0; ufc=0
# build structured candidates a_i = f_i * prod_{j!=i} d_j to get many UF examples
primes=[2,3,5,7,11,13]
for trial in range(4000):
    n=random.choice([3,4])
    ds=random.sample([2,3,5,7,11,13],n)
    fs=[random.choice([1,1,2,3,4,5,6,9,11,13]) for _ in range(n)]
    A=[fs[i]*math.prod(ds[j] for j in range(n) if j!=i) for i in range(n)]
    if len(set(A))<n or max(A)>6000 or not mingen(A): continue
    cnt+=1
    u=good(A)
    if n<=4: assert u==uf_lists(A)
    ufc+=u
    assert u==rhs(A),(A,u)
print("checked",cnt,"UF",ufc)
