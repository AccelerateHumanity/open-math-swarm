# Independent check of the statement (exact rational arithmetic).
# Index computed from the definition: A = finite union of closed intervals,
# c(A) = (largest gap)/(diameter), 0 for a point.
import random, itertools
from fractions import Fraction as F
random.seed(5)
def norm(I):
    I=sorted(I); out=[list(I[0])]
    for a,b in I[1:]:
        if a<=out[-1][1]: out[-1][1]=max(out[-1][1],b)
        else: out.append([a,b])
    return [tuple(x) for x in out]
def add(A,B): return norm([(a+c,b+d) for a,b in A for c,d in B])
def convex_at(A,t):   # is A + t conv A an interval? (direct from the definition)
    m,M=A[0][0],A[-1][1]
    return len(norm([(a+t*m,b+t*M) for a,b in A]))==1
def idx(A):
    d=A[-1][1]-A[0][0]
    c=F(0) if d==0 else max([F(0)]+[F(y[0]-x[1])/d for x,y in zip(A,A[1:])])
    assert convex_at(A,c) and (c==0 or not convex_at(A,c*F(999,1000)))
    return c
r=lambda c:(1-c)/(1+c)
def cand(c):
    k=len(c); S=[sum(2**j*r(x) for j,x in enumerate(p)) for p in itertools.permutations(c)]
    return max(F(0),min((1-s)/(2**k-1+s) for s in S)),min(itertools.permutations(c),key=lambda p:(1-sum(2**j*r(x) for j,x in enumerate(p)))/(2**k-1+sum(2**j*r(x) for j,x in enumerate(p))))
def rset():
    n=random.randint(1,4); scale=random.choice([1,2,4,8]); x=random.randint(-5,5); I=[]
    for _ in range(n):
        l=random.choice([0,0,0,1,2]); I.append((F(x),F(x+l))); x+=l+random.choice([1,3,10,30])*scale
    return norm(I)
bad=0;tight=0;N=30000
for _ in range(N):
    k=random.randint(1,4); A=[rset() for _ in range(k)]
    B=A[0]
    for X in A[1:]: B=add(B,X)
    v=idx(B); w=cand([idx(X) for X in A])[0]
    bad+=v<w; tight+=(v==w and w>0)
print("lower bound: instances",N,"violations",bad,"equalities with positive value",tight)
bad=0;n=0
vals=[F(0),F(1,4),F(1,2),F(4,5),F(19,20),F(1)]
for k in (1,2,3,4):
    for c in itertools.product(vals,repeat=k):
        w,p=cand(c); B=[(F(0),F(0))]
        for j,x in enumerate(p):
            X=norm([(F(0),2**j*r(x)),(F(2**j),2**j*(1+r(x)))]); assert idx(X)==x; B=add(B,X)
        n+=1; bad+=idx(B)!=w
        if k==1: assert w==c[0]
        if all(x==0 for x in c): assert w==0
        if all(x==1 for x in c): assert w==F(1,2**k-1)
print("attainment: grid points",n,"failures",bad)
