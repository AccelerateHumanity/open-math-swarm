# Literal check of the Lean conventions: character of the left ideal C[S_n] a_T b_T
# (row symmetrizer times column antisymmetrizer, product = composition (p*q)(x)=p(q(x)))
# against Murnaghan-Nakayama, for random tableaux; then the inequality for all I.
import random
from fractions import Fraction as F
from itertools import permutations, combinations, product
from math import factorial
from functools import lru_cache
@lru_cache(None)
def mn(la,mu):
    if not mu: return 1
    m=len(la);B=[la[i]+m-1-i for i in range(m)];k=mu[0];t=0
    for b in B:
        if b>=k and b-k not in B:
            s=sum(1 for x in B if b-k<x<b)
            N=sorted([x for x in B if x!=b]+[b-k],reverse=True)
            t+=(-1)**s*mn(tuple(N[i]-(m-1-i) for i in range(m)),mu[1:])
    return t
def ctype(p):
    s=set();r=[]
    for i in range(len(p)):
        l=0
        while i not in s: s.add(i);i=p[i];l+=1
        if l:r.append(l)
    return tuple(sorted(r,reverse=True))
def stab(f,n):
    cl={}
    for i in range(n): cl.setdefault(f[i],[]).append(i)
    cl=list(cl.values());out=[]
    for ch in product(*[list(permutations(c)) for c in cl]):
        p=[0]*n
        for c,d in zip(cl,ch):
            for x,y in zip(c,d): p[x]=y
        out.append(tuple(p))
    return out
def sgn(p): return (-1)**(len(p)-len(ctype(p)))
def czsize(mu):
    z=1
    for k in set(mu): z*=k**mu.count(k)*factorial(mu.count(k))
    return z
def spechtchar(shape,seed):
    n=sum(shape);cells=[(i,j) for i,r in enumerate(shape) for j in range(r)]
    random.Random(seed).shuffle(cells)
    r=[c[0] for c in cells];c=[x[1] for x in cells]
    e={}
    for p in stab(r,n):
        for q in stab(c,n):
            g=tuple(p[q[i]] for i in range(n));e[g]=e.get(g,0)+sgn(q)
    # e*e = kappa e; kappa = coefficient of 1 in e*e
    def inv(g):
        h=[0]*n
        for i,x in enumerate(g):h[x]=i
        return tuple(h)
    kap=sum(v*e.get(inv(g),0) for g,v in e.items())   # e(1)=1
    assert e[tuple(range(n))]==1
    cs={}
    for g,v in e.items(): t=ctype(g);cs[t]=cs.get(t,0)+v
    # trace of x -> s x e/kappa on C[S_n] = (1/kappa) sum_g e(g^-1 s^-1 g)
    return lambda mu:F(czsize(mu)*cs.get(mu,0),kap)
for n in (7,):
    sh=[(n-1,1),(2,2)+(1,)*(n-4),(n-3,2,1)]
    X=[]
    for s in sh:
        for seed in (1,2):
            ch=spechtchar(s,seed)
            for k in range(1,n+1):
                mu=(k,)+(1,)*(n-k)
                assert ch(mu)==mn(s,mu),(s,mu)
        X.append(ch)
    print("n=7 dims",[int(ch((1,)*n)) for ch in X])
    for r in range(n-1):
        for J in combinations(range(2,n-1),r):
            I=J+(n-1,)
            L=[sum(factorial(n)//czsize((k,)+(1,)*(n-k))*ch((k,)+(1,)*(n-k))/ch((1,)*n) for k in I) for ch in X]
            assert L[2]<max(L[:2]); print(I,*L)
