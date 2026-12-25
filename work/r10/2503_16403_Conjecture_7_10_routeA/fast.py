# connected lam/mu, l>m: c1(lam/mu) = sum_{j=2}^{l'} (-1)^j q_{j,m}(n,lam_j) N_j   (l=m: Beta(m,n-mu_m-m+1)) (n=lam_1, l'=l or l+1 with l'-m even, lam_{l+1}=0)
from fractions import Fraction as F
from functools import lru_cache
from math import factorial as f, comb
@lru_cache(None)
def bern(k):
    if k==0: return F(1)
    return -sum(comb(k+1,i)*bern(i) for i in range(k))/F(k+1)   # B_1=-1/2
@lru_cache(None)
def q(j,n,b,m): # L( (A0 B0 (h(n-b)+n(j-1)))|_{h->h-m} ), L(h^k)=B_k
    p=[1]
    def mul(p,c0,c1):
        r=[0]*(len(p)+1)
        for i,x in enumerate(p): r[i]+=c0*x; r[i+1]+=c1*x
        return r
    if b==0: # F = w_1 = C(h+n-1,n-1)
        for r in range(1,n): p=mul(p,r-m,1)
        return sum(x*bern(i) for i,x in enumerate(p))/f(n-1)
    for r in range(1,n): p=mul(p,r-m,1)
    for r in range(j,j+b-1): p=mul(p,r-m,1)
    p=mul(p,n*(j-1)-m*(n-b),n-b)
    return sum(x*bern(i) for i,x in enumerate(p))/(f(n)*f(b))
def N(j,lam,mu): # lam has l' entries (last may be 0)
    l=len(lam); m=len(mu)
    e=[None]+[lam[p] if p+1<j else lam[p+1] for p in range(1,l-1)] # e_p = lam_{p+1} or lam_{p+2} (1-indexed)
    s=lambda p: mu[p-1] if p<=m else 0
    for p in range(1,min(j-1,l-1)):
        if s(p)>e[p]: return 0
    # drops d_p for p=j-1..l-2, d_p in [s_p,e_p], d_p<d_{p-1} or (both 0 and free)
    dist=None
    for p in range(j-1,l-1):
        lo,hi=s(p),e[p]
        if lo>hi: return 0
        if dist is None: dist=[1 if lo<=d<=hi else 0 for d in range(lam[0]+1)]
        else:
            suf=0; new=[0]*(lam[0]+1)
            for d in range(lam[0],-1,-1):
                v=suf+(dist[0] if d==0 and p-1>m else 0)
                if lo<=d<=hi: new[d]=v
                suf+=dist[d]
            dist=new
    return 1 if dist is None else sum(dist)
def beta(a,b): return F(f(a-1)*f(b-1),f(a+b-1))
def c1(lam,mu):
    lam=tuple(lam); m=len(mu); n=lam[0]
    if len(lam)==m: return beta(m,n-mu[-1]-m+1)
    if (len(lam)-m)%2: lam=lam+(0,)
    r=F(0)
    for j in range(2,len(lam)+1):
        r+=(-1)**j*q(j,n,lam[j-1],m)*N(j,lam,mu)
    return r
