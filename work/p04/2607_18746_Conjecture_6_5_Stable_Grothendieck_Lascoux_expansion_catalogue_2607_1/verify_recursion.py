import itertools,sys
from functools import lru_cache
from collections import defaultdict
# beta=1; graded so recoverable
def add(p,q,c=1):
    r=defaultdict(int,p)
    for k,v in q.items(): r[k]+=c*v
    return {k:v for k,v in r.items() if v}
def mulx(S,p): # S iterable of 0-based indices
    out={}
    for k,v in p.items():
        l=list(k)
        for i in S:l[i]+=1
        out[tuple(l)]=v
    return out
def dd(i,p):
    r=defaultdict(int)
    for k,v in p.items():
        a,b=k[i],k[i+1]
        s=1
        if a<b: a,b,s=b,a,-1
        for c in range(b,a):
            l=list(k); l[i]=c; l[i+1]=a+b-1-c; r[tuple(l)]+=s*v
    return {k:v for k,v in r.items() if v}
def pi(i,p): return dd(i,add(mulx([i],p),mulx([i,i+1],p)))
@lru_cache(None)
def _L(a):
    for i in range(len(a)-1):
        if a[i]<a[i+1]:
            l=list(a); l[i],l[i+1]=l[i+1],l[i]
            return tuple(sorted(pi(i,dict(_L(tuple(l)))).items()))
    return ((a,1),)
def L(a): return dict(_L(tuple(a)))
def expand(p):
    # lead term: lowest degree; among, key-poly triangular: choose min degree, then monomial k with sorted dominance max?, most 'reverse'
    p=dict(p); out={}
    while p:
        d=min(sum(k) for k in p)
        ks=[k for k in p if sum(k)==d]
        # key poly kappa_a: a is revlex-extremal: a has the largest in reverse-lex among monomials
        k=max(ks,key=lambda k:k[::-1])
        out[k]=p[k]; p=add(p,L(k),-p[k])
    return out
# beta=1 check of Gc recursion versus definition by D ops, and Z positivity with Top condition
import random
def p(i,f): return pi(i,f)
def D(i,f): return dd(i,add(f,mulx([i+1],f)))
def step(c,i): # c_i>c_{i+1}
    l=list(c); l[i],l[i+1]=c[i+1],c[i]-1; return tuple(l)
def Gdef(c,n): # c len n, c_i<=n-1-i ; polys in n vars
    for i in range(n-1):
        if c[i]<=c[i+1]:
            l=list(c); l[i]=c[i+1]+1; l[i+1]=c[i]
            return D(i,Gdef(tuple(l),n))
    return {tuple(c):1}
def Gc(h,c,n):
    if h==0: return {(0,)*n:1}
    z=min(c[:h]); j=list(c).index(z)
    ch=[c[k]-z-1 if k<j else c[k+1]-z for k in range(h-1)]
    f=Gc(h-1,ch,n)
    for _ in range(z): f=mulx(range(h),f)
    for k in range(h-2,j-1,-1): f=p(k,f)
    return mulx(range(j),f)
for n in (3,4,5):
    for c in itertools.product(*[range(n-i) for i in range(n)]):
        assert Gdef(c,n)==Gc(n,c,n),c
print("G ok")
def Es(s,k,f):
    for i in range(s,s+k): f=p(i,f)
    return f
def Z(s,W,f):
    if not W: return f
    g=Z(s+1,W[1:],f)
    if W[0]=='S': return mulx([s],g)
    return Es(s,len(W)-1,add(g,mulx([s],g)))
cnt=0
n=5
for a in itertools.product(range(3),repeat=n):
  for r in range(0,n):
    if all(a[i]>=a[i+1] for i in range(n-1) if i!=r-1):
      M=max(a)
      for W in itertools.product('ST',repeat=r):
        e=expand(Z(0,W,L(a))); cnt+=1
        for b,v in e.items():
            assert v>0 and max(b)<=M+1 and (max(b)<=M or any(b[i]==M+1 for i in range(r))),(a,r,W,e)
print("Z ok",cnt)
