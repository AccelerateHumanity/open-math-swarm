"""4-part coefficients of X_T^T for spiders via the bicoloured independence polynomial,
checked against brute-force enumeration of all endomorphisms for small n."""
import sys, itertools
from collections import Counter, defaultdict
from functools import lru_cache
def parts(n,m=None):
    if m is None:m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def mul(p,q):
    r=defaultdict(int)
    for (a,b),c in p.items():
        for (d,e),f in q.items(): r[a+d,b+e]+=c*f
    return r
def add(p,q):
    r=defaultdict(int,p)
    for k,v in q.items(): r[k]+=v
    return r
# torso in class A (weight exponent second coord u); position k odd -> class B (s)
@lru_cache(None)
def leg(L,start):  # independent sets on positions start..L
    if start>L: return {(0,0):1}
    w=(1,0) if start%2 else (0,1)
    return dict(add(leg(L,start+1), mul({w:1},leg(L,start+2))))
def bip(lam):
    P={(0,0):1};Q={(0,1):1}
    for l in lam: P=mul(P,leg(l,1));Q=mul(Q,leg(l,2))
    return add(P,Q)
def data(lam):
    n=1+sum(lam);l=len(lam);A=1+sum(x//2 for x in lam);B=n-A;r1=lam.count(1)
    N4=(l-r1)*(l-1)+n-1-2*l+r1
    E=Counter()
    for (s,u),c in bip(lam).items():
        if 0<s<B and 0<u<A: E[tuple(sorted((s,B-s,u,A-u),reverse=True))]+=c
    return n,l,A,B,N4,E
def full4(lam):
    n,l,A,B,N4,E=data(lam)
    D=Counter({k:2*N4*v for k,v in E.items()})
    from math import factorial as f, comb
    # star images: class X -> centre, other class onto 3 leaves
    for X,Y in ((A,B),(B,A)):
        for a in range(1,Y):
            for b in range(1,Y-a):
                c=Y-a-b
                D[tuple(sorted((X,a,b,c),reverse=True))]+=comb(l,3)*f(Y)//f(a)//f(b)//f(c)
    return +D
def brute(lam,k=4):
    adj=[[]];par=[None]
    for L in lam:
        p=0
        for _ in range(L): adj.append([p]);par.append(p);adj[p].append(len(adj)-1);p=len(adj)-1
    n=len(adj);C=Counter();f=[0]*n
    def rec(i):
        if i==n:
            t=tuple(sorted(Counter(f).values(),reverse=True))
            C[t]+=1;return
        for y in adj[f[par[i]]]: f[i]=y;rec(i+1)
    for v in range(n): f[0]=v;rec(1)
    return C
if __name__=="__main__":
    for n in range(4,10):
        for lam in parts(n-1):
            if len(lam)>=3 and len(lam)<=5:
                b={k:v for k,v in brute(lam).items() if len(k)==4}
                assert b==dict(full4(lam)),(lam,b,full4(lam))
    print("formula ok n<=9 (legs<=5)")
    N=int(sys.argv[1])
    for n in range(4,N+1):
        seen={}
        cnt=0;bad=0
        for lam in parts(n-1):
            if len(lam)<3: continue
            cnt+=1
            _,l,A,B,N4,E=data(lam)
            key=hash((l,min(A,B),frozenset(E.items())))
            if key in seen: bad+=1; print("COLL",seen[key],lam)
            seen[key]=lam
        print(n,cnt,bad,flush=True)
