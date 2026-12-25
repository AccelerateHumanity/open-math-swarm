"""Numerical sanity checks (floating point, not a proof) for the lemmas in writeup.md.
 1. f(X) <= f(X u corners) for random X.
 2. pinwheel theorem: if X minus the corners avoids T_AB(t) and the central square, f(X u corners) <= 3."""
import random
from math import sin,cos,pi
def hp(X):
    n=len(X);d=[[(a[0]-b[0])**2+(a[1]-b[1])**2 for b in X] for a in X];N=1<<n;I=float('inf')
    dp=[[I]*n for _ in range(N)]
    for i in range(n):dp[1<<i][i]=0
    for s in range(N):
        for i in range(n):
            c=dp[s][i]
            if c<I:
                for j in range(n):
                    if not s>>j&1:
                        t=s|1<<j
                        if c+d[i][j]<dp[t][j]:dp[t][j]=c+d[i][j]
    return min(dp[-1])
C=[(0.,0.),(1.,0.),(1.,1.),(0.,1.)]
def rot(p,k):            # rotate by -90k degrees about the centre: side k -> side AB
    x,y=p
    for _ in range(k):x,y=y,1-x
    return x,y
def inT(p,t):            # T_AB(t): angle t at A=(0,0), pi/2-t at B=(1,0)
    x,y=p;return y>=0 and y*cos(t)<=x*sin(t)+1e-12 and y*sin(t)<=(1-x)*cos(t)+1e-12
random.seed(1);R=random.random;w1=0;w2=0
snap=lambda v:random.choice([0,.5,1]) if R()<.3 else v
for _ in range(400):
    X=[(R(),R()) for _ in range(random.randint(2,6))]
    a,b=hp(X),hp(X+C);w1=max(w1,a-b)
for _ in range(1000):
    t=R()*pi/2;m=random.randint(1,5);X=[]
    while len(X)<m:
        p=(snap(R()),snap(R()))
        if p in C or p in X or inT(p,t):continue
        if any(inT(rot(p,k),t) for k in (1,2,3)):X.append(p)
        elif R()<0:pass
    w2=max(w2,hp(X+C))
print("max f(X)-f(X u corners) =",w1,"(should be <= 0)")
print("max f in pinwheel test  =",w2,"(should be <= 3)")
