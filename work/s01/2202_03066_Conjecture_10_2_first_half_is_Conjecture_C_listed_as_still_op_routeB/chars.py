"""Murnaghan-Nakayama characters; multiplicities of [lam] in S^2, A^2 of [rho_k]."""
from functools import lru_cache
from math import factorial
from collections import Counter
from fractions import Fraction
import sys
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield (); return
    for i in range(min(n,m),0,-1):
        for p in parts(n-i,i): yield (i,)+p
@lru_cache(None)
def chi(lam,mu):
    if not mu: return 1
    k=mu[0]; L=len(lam); b=[lam[i]+L-1-i for i in range(L)]; s=0; B=set(b)
    for x in b:
        y=x-k
        if y<0 or y in B: continue
        ht=sum(1 for z in b if y<z<x)
        c=sorted([z for z in b if z!=x]+[y],reverse=True)
        nu=tuple(v for v in (c[i]-(L-1-i) for i in range(L)) if v>0)
        s+=(-1)**ht*chi(nu,mu[1:])
    return s
def z(mu):
    r=1
    for a,m in Counter(mu).items(): r*=a**m*factorial(m)
    return r
def sq(mu):
    o=[]
    for a in mu: o+= [a] if a%2 else [a//2,a//2]
    return tuple(sorted(o,reverse=True))
def split(rho):
    n=sum(rho); P=list(parts(n)); f={m:chi(rho,m) for m in P}
    out={}
    for lam in P:
        g=sum(Fraction(f[m]**2*chi(lam,m),z(m)) for m in P if f[m])
        d=sum(Fraction(f[sq(m)]*chi(lam,m),z(m)) for m in P if f[sq(m)])
        out[lam]=(int((g+d)/2),int((g-d)/2)); assert (g+d)%2==0
    return out
if __name__=="__main__":
    for k in range(1,int(sys.argv[1])+1):
        r=split(tuple(range(k,0,-1)))
        print(k,"not in S2:",[l for l in r if r[l][0]==0],"not in A2:",[l for l in r if r[l][1]==0])
        if k in(3,): print(r)
        if k==4: print("2^5:",r[(2,)*5])
