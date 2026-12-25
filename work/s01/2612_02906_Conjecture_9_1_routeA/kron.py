"""Exact Kronecker data for staircases.  chi_all(mu): dict lambda->chi^lambda(mu) via Murnaghan-Nakayama (adding rim hooks, beta-sets)."""
import sys
from fractions import Fraction
from functools import lru_cache
from math import factorial
from collections import Counter
def parts(n,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for r in parts(n-k,k): yield (k,)+r
@lru_cache(None)
def addhooks(lam,k):
    """all (mu,sign) with mu/lam a rim hook of size k"""
    L=len(lam)+k; b=[ (lam[i] if i<len(lam) else 0)+L-1-i for i in range(L)]
    s=set(b); out=[]
    for x in b:
        y=x+k
        if y in s: continue
        sg=(-1)**sum(1 for z in b if x<z<y)
        c=sorted((s-{x})|{y},reverse=True)
        out.append((tuple(v for v in (c[i]-(L-1-i) for i in range(L)) if v),sg))
    return out
def pind(vec,k):
    r=Counter()
    for l,c in vec.items():
        for m,s in addhooks(l,k): r[m]+=s*c
    return Counter({a:b for a,b in r.items() if b})
def chars(n,odd=False):
    """yield mu, {lambda:chi^lambda(mu)}"""
    def rec(rem,mx,vec,mu):
        if rem==0: yield mu,vec; return
        for k in range(1,min(rem,mx)+1):
            if odd and k%2==0: continue
            yield from rec(rem-k,k if False else mx,vec,mu) if False else rec2(rem,k,vec,mu)
    def rec2(rem,k,vec,mu):
        yield from go(rem-k,k,pind(vec,k),mu+(k,))
    def go(rem,mn,vec,mu):
        if rem==0: yield mu,vec; return
        for k in range(mn,rem+1):
            if odd and k%2==0: continue
            if rem-k!=0 and rem-k<k: continue
            yield from go(rem-k,k,pind(vec,k),mu+(k,))
    yield from go(n,1,Counter({():1}),())
def z(mu):
    r=1
    for k,m in Counter(mu).items(): r*=k**m*factorial(m)
    return r
def square(shape,odd=False):
    n=sum(shape); t=Counter(); N=factorial(n)
    for mu,vec in chars(n,odd):
        a=vec.get(shape,0)
        if a:
            w=a*a*(N//z(mu))
            for l,c in vec.items(): t[l]+=w*c
    assert all(v%N==0 for v in t.values())
    return {l:v//N for l,v in t.items() if v}
def stair(m): return tuple(range(m,0,-1))
def hookD(m): return tuple(sorted(range(2*m-1,0,-4)))
def chi(mu):
    v=Counter({():1})
    for k in sorted(mu): v=pind(v,k)
    return v
