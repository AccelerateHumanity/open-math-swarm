"""g(rho_m,rho_m,lambda) for all lambda, and chi^lambda(D_m); classes with only odd parts suffice (rho_m is a 2-core)."""
import sys, numpy as np, pickle, os
from math import factorial
from functools import lru_cache
import scipy.sparse as sp
def parts(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
@lru_cache(None)
def P(n):
    L=list(parts(n)); return L,{x:i for i,x in enumerate(L)}
def ribbons(lam,k):
    """(mu, height) with lam/mu a connected ribbon of size k"""
    l=len(lam); b=[lam[i]+l-1-i for i in range(l)]; S=set(b); out=[]
    for i,x in enumerate(b):
        y=x-k
        if y>=0 and y not in S:
            ht=sum(1 for z in b if y<z<x)
            c=sorted(b[:i]+b[i+1:]+[y],reverse=True)
            out.append((tuple(v for v in (c[j]-(l-1-j) for j in range(l)) if v),ht))
    return out
@lru_cache(None)
def R(n,k):
    A,_=P(n);B,ib=P(n-k); r=[];c=[];d=[]
    for i,x in enumerate(A):
        for mu,h in ribbons(x,k): r.append(i);c.append(ib[mu]);d.append((-1)**h)
    return sp.csr_matrix((d,(r,c)),shape=(len(A),len(B)),dtype=np.int64)
@lru_cache(None)
def oddcl(n): return [x for x in P(n)[0] if all(a%2 for a in x)] if n<30 else list(oddp(n))
def oddp(n,m=None):
    if m is None: m=n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        if k%2:
            for r in oddp(n-k,k): yield (k,)+r
@lru_cache(None)
def ch(mu):
    if not mu: return np.array([1],dtype=np.int64)
    return R(sum(mu),mu[0])@ch(mu[1:])
def z(mu):
    r=1
    for a in set(mu): c=mu.count(a); r*=a**c*factorial(c)
    return r
def G(m):
    fn=f'/root/lab/tmp/kron{m}.pkl'
    if os.path.exists(fn): return pickle.load(open(fn,'rb'))
    N=m*(m+1)//2; L,ix=P(N); rho=tuple(range(m,0,-1)); f=factorial(N)
    tot=np.zeros(len(L),dtype=object)
    for mu in oddp(N):
        c=ch(mu); v=int(c[ix[rho]])
        if v: tot=tot+c.astype(object)*(v*v*(f//z(mu)))
    g=[int(t)//f for t in tot]; assert all(int(t)%f==0 for t in tot)
    D=tuple(range(2*m-1,0,-4)); F=[abs(int(x)) for x in ch(D)]
    r=(dict(zip(L,g)),dict(zip(L,F))); os.makedirs('/root/lab/tmp',exist_ok=True); pickle.dump(r,open(fn,'wb')); return r
