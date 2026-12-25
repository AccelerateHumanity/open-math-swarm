"""Independent check from the paper's literal definitions (1-based): |Lev_n|, total records, exact mean of
FS(u,v) by formula (1.2), and the bound FS >= 2n - rec(u) - rec(v)."""
from itertools import permutations
from fractions import Fraction
def mul(a,b): return tuple(a[b[i]-1] for i in range(len(b)))
def inv(a):
    r=[0]*len(a)
    for i,x in enumerate(a): r[x-1]=i+1
    return tuple(r)
def ln(a): return sum(a[i]>a[j] for i in range(len(a)) for j in range(i+1,len(a)))
def s(i,n): r=list(range(1,n+1)); r[i-1],r[i]=r[i],r[i-1]; return tuple(r)
def group(gens,n):
    e=tuple(range(1,n+1)); S={e}; Q=[e]
    while Q:
        a=Q.pop()
        for g in gens:
            b=mul(a,g)
            if b not in S: S.add(b); Q.append(b)
    return S
def booleans(n):   # products of distinct simple transpositions
    B=set()
    def go(a,left):
        B.add(a)
        for i in left: go(mul(a,s(i,n)),left-{i})
    go(tuple(range(1,n+1)),frozenset(range(1,n))); return B
def FS1(w):
    m=len(w)
    while m>1 and w[m-1]==m: m-=1
    return m
def chi(w): return [int(any(w[k]>w[j] for k in range(j))) for j in range(len(w))]
for n in range(1,7):
    B=booleans(n); W0={}; L=[]
    for w in permutations(range(1,n+1)):
        x=inv(w); I=tuple(i for i in range(1,n) if x[i-1]>x[i])
        if I not in W0:
            G=group([s(i,n) for i in I],n); m=max(map(ln,G)); T=[g for g in G if ln(g)==m]; assert len(T)==1; W0[I]=T[0]
        if mul(W0[I],w) in B: L.append(w)
    X=[(chi(w),FS1(w)) for w in L]; tot=0
    from collections import Counter
    C=Counter((tuple(sum(c[i:]) for i in range(n+1)),f) for c,f in X)
    for (a,f),p in C.items():
        for (b,g),q in C.items():
            v=max(a[i]+b[i]+i for i in range(1+max(f,g))); assert v>=a[0]+b[0]; tot+=v*p*q
    print(n,len(L),sum(n-sum(c) for c,_ in X),float(Fraction(tot,len(L)**2)))
