"""Independent recheck of the proof of Conjecture 21 (arXiv:2611.26110).
A: hull volume/dimension of Koz(n)+shift_d Koz(n) from its vertices (floating point) vs the formula.
B: the water-filling cover, with exact rationals on random decreasing sequences (incl. ties/extremes).
C: log-concavity, the binomial inequalities and T(d+1)>=T(d), exact integers."""
import random, itertools
from fractions import Fraction as Fr
from math import comb, prod, factorial
import numpy as np
from scipy.spatial import ConvexHull
def F(n,e):  # as in the Lean file
    return sum(comb(n-1+e,e+j)*prod(comb(n,i+2) for i in range(e+j))*prod(comb(n,j+2+i) for i in range(n-1-j)) for j in range(n-e))
cnt=0
for n in range(1,7):
    for d in range(0,n+3):
        V=[[comb(n,k) if k<=j else 0 for k in range(n+1)] for j in range(1,n+1)]
        P=np.array([[ (p[k] if k<=n else 0)+(q[k-d] if 0<=k-d<=n else 0) for k in range(n+d+1)] for p in V for q in V],float)
        D=np.linalg.matrix_rank(P-P[0]) if len(P)>1 else 0
        e=min(d,n-1); assert D==n-1+e,(n,d,D)
        if D>7: continue
        keep=[k for k in range(n+d+1) if np.ptp(P[:,k])>0]; assert len(keep)==D
        S=P[:,keep]
        scale=np.ptp(S,axis=0) if D else np.array([])
        vol=1.0 if D==0 else (np.ptp(S) if D==1 else ConvexHull(S/scale).volume*np.prod(scale))
        r=vol*factorial(D)/F(n,e); assert abs(r-1)<1e-6,(n,d,r); cnt+=1
print("A ok, cases",cnt)
random.seed(1); m=0
def seq(n):
    q=random.choice([1,2,3,12,1000])
    s=sorted((Fr(random.randint(0,q),q) for _ in range(n-1)),reverse=True)
    return [Fr(1),Fr(1)]+s
for n in range(1,10):
    for d in range(n):
        for _ in range(400):
            mu,nu=seq(n),seq(n); N=n+d
            c=lambda k: comb(n,k) if 0<=k<=n else 0
            v=lambda a,b,k:(c(k)*a[k] if k<=n else 0)+(c(k-d)*b[k-d] if 0<=k-d<=n else 0)
            x=[v(mu,nu,k) for k in range(N+1)]
            Q=[x[k]-c(k-d) for k in range(N+1)]
            t=max([k for k in range(d+1,n+1) if Q[k]>0],default=d+1)
            a=[Q[k]/c(k) if k<=t else Fr(0) for k in range(n+1)]
            b=[Fr(1) if k+d<=t else x[k+d]/c(k) for k in range(n+1)]
            for s in (a,b):
                assert s[0]==1==s[1] and all(s[i]>=s[i+1] for i in range(n)) and s[n]>=0
            assert [v(a,b,k) for k in range(N+1)]==x and 0<=t-d-1<n-d; m+=1
print("B ok, points",m)
for n in range(1,81):
    c=[comb(n,k) for k in range(n+2)]
    assert all(c[k]*c[k]>=c[k-1]*c[k+1] for k in range(1,n+1))
    vals=[F(n,e) for e in range(n)]
    for e in range(n-1):
        T=lambda j,e:comb(n-1+e,e+j)*prod(c[i+2] for i in range(e+j))*prod(c[j+2+i] for i in range(n-1-j))
        assert vals[e+1]>=vals[e] and T(0,e+1)>=2*T(0,e) and T(n-1-e,e)<=T(0,e)
print("C ok"); print([[F(n,e) for e in range(n)] for n in (3,4,5)])
