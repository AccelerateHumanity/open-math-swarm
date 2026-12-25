"""Independent exact check of the key identities in T. Correia's proof (doi 10.5281/zenodo.25343714):
the formula for c_1, the inversion lemma, and c_1 >= 2^(L-1) B(L,L), against c_1 obtained
directly from the definition (chains of order ideals), for connected shifted skew shapes."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial as f
import sys
N=int(sys.argv[1])
B=lambda a,b:F(f(a-1)*f(b-1),f(a+b-1))
def strict(n,m):           # strict partitions with parts <= m, total <= n
    yield ()
    for a in range(1,min(n,m)+1):
        for r in strict(n-a,a-1): yield (a,)+r
@lru_cache(None)
def omega(lam,mu,t):       # order-preserving maps to {1..t}: peel off the lower ideal nu/mu mapped to 1
    if lam==mu: return 1
    if t==0: return 0
    return sum(omega(lam,nu,t-1) for nu in between(lam,mu))
@lru_cache(None)
def between(lam,mu):       # strict nu, mu<=nu<=lam (padded with zeros)
    out=[()]
    for a,b in zip(lam,mu):
        out=[o+(c,) for o in out for c in range(b,a+1) if not o or c<o[-1] or c==o[-1]==0]
    return out
def poly(lam,mu):          # all coefficients, by Newton interpolation at 0..n
    n=sum(lam)-sum(mu); v=[F(omega(lam,mu,t)) for t in range(n+1)]
    d=[]
    while v: d.append(v[0]); v=[y-x for x,y in zip(v,v[1:])]
    P=[F(0)]*(n+1); b=[F(1)]
    for k in range(n+1):
        for i,c in enumerate(b): P[i]+=d[k]*c
        nb=[F(0)]*(len(b)+1)
        for i,c in enumerate(b): nb[i+1]+=c/(k+1); nb[i]-=c*k/(k+1)
        b=nb
    return P
def formula(x,mu):
    L=x[0];h=len(x)-1;p=sum(m>0 for m in mu)
    if p==h+1: return B(L-mu[h]-h,h+1),None
    u=[0]+[mu[i-1] if i<=p else 1 for i in range(1,h+1)]
    M=lambda i,j: comb(x[i]-u[j]+i-j,i-j) if x[i]>=u[j] else 0
    W=[0]*(h+1)
    for j in range(h,0,-1): W[j]=(j>p)-sum((-1)**(i-j)*M(i,j)*W[i] for i in range(j+1,h+1))
    assert all(w>=0 for w in W)
    C=lambda i,y:F(y+2*i-L,y+L)*B(L-i,y+i)
    return B(L-h,h+1)-sum(W[i]*C(i,x[i]) for i in range(1,h+1)), 2**(L-1)*B(L,L)
cnt=tot=0; eq=[]
for A in range(1,N+8):
  for lam in strict(A,A):
    if sum(lam)!=A: continue
    for m in strict(A-1,lam[0]):
        if len(m)>len(lam): continue
        mu=m+(0,)*(len(lam)-len(m)); n=A-sum(mu)
        if n>N or any(a<b for a,b in zip(lam,mu)): continue
        P=poly(lam,mu); tot+=1; assert min(P)>=0,(lam,mu)
        h=len(lam)-1
        conn=all(a>b for a,b in zip(lam,mu)) and all(lam[i+1]>=max(mu[i],1) for i in range(h))
        if not conn: continue
        g,lb=formula(lam,mu); assert g==P[1],(lam,mu,g,P[1])
        if lb is not None:
            assert g>=lb
            if g==lb: eq.append(lam if not any(mu) else (lam,mu))
        else: assert g>0
        cnt+=1
print("shapes",tot,"connected, formula exact and bound true",cnt,"equality at",eq)
