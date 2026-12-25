"""Weighted version: leg l has weight z_l on both of its elements. Exact check of
Gamma = [prod (1+2z_l)] [prod 2z_l] * ( (h1+h2)/2 - (a1+a2)/4 - (h1-a1)(h2-a2) ),
a_i = sum z^2/(1+2z), h_i = sum z/2 over the legs of block i; then the smallest p+q with Gamma<0."""
from fractions import Fraction as F
from collections import Counter
import random
def rank(vs):
    b=[]
    for v in vs:
        for w in b: v=min(v,v^w)
        if v: b.append(v)
    return len(b)
def brute(p,q,z):
    n=p+q; t=1<<n; E=[1<<i for i in range(n)]+[1<<i|t for i in range(n)]; w=z+z
    e=(1<<p)-1; f=((1<<q)-1)<<p; c=Counter()
    for S in range(1<<2*n):
        J=[j for j in range(2*n) if S>>j&1]; A=[E[j] for j in J]
        if rank(A)==len(A):
            W=F(1)
            for j in J: W*=w[j]
            c[rank(A+[e])==len(A),rank(A+[f])==len(A)]+=W
    return c[1,1]*c[0,0]-c[1,0]*c[0,1]
def bracket(z1,z2):
    a=[sum(z*z/(1+2*z) for z in Z) for Z in (z1,z2)]; h=[sum(z/2 for z in Z) for Z in (z1,z2)]
    return (h[0]+h[1])/2-(a[0]+a[1])/4-(h[0]-a[0])*(h[1]-a[1])
random.seed(1)
for p,q in [(1,1),(1,2),(2,2),(2,3)]:
    z=[F(random.randint(1,9),random.randint(1,9)) for _ in range(p+q)]; c=F(1)
    for x in z: c*=(1+2*x)*2*x
    assert brute(p,q,z)==c*bracket(z[:p],z[p:]); print("ok",p,q)
for tot in range(20,26):
    best=min((bracket([F(i,50)]*p,[F(j,50)]*(tot-p)),p,i,j) for p in range(8,tot//2+1) for i in range(10,120,2) for j in range(10,120,2))
    print("legs",tot,"min bracket on grid %.4f"%best[0],"p,50z1,50z2 =",best[1:])
