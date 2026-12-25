# Independent recheck of every step of the proof, exact rational arithmetic.
import itertools, random
from fractions import Fraction as F
random.seed(20)
def norm(I):
    I=sorted(I); o=[list(I[0])]
    for a,b in I[1:]:
        if a<=o[-1][1]: o[-1][1]=max(o[-1][1],b)
        else: o.append([a,b])
    return o
def add(A,B): return norm([(a+c,b+d) for a,b in A for c,d in B])
def gap(A): return max([0]+[y[0]-x[1] for x,y in zip(A,A[1:])])
def diam(A): return A[-1][1]-A[0][0]
def convex_at(A,t): return len(norm([(a+t*A[0][0],b+t*A[-1][1]) for a,b in A]))==1
def c(A):
    d=diam(A); v=F(gap(A),d) if d else F(0)
    assert convex_at(A,v) and (v==0 or not convex_at(A,v*F(9999,10000)))   # c = gap/diam, from the definition
    return v
r=lambda x:(1-x)/(1+x)
def cand(cs):
    k=len(cs); S=[sum(2**j*r(x) for j,x in enumerate(p)) for p in itertools.permutations(cs)]
    v=max(F(0),min((1-s)/(2**k-1+s) for s in S))
    s=sum(2**j*x for j,x in enumerate(sorted(map(r,cs))))
    assert v==max(F(0),(1-s)/(2**k-1+s))          # minimum is at r increasing
    return v
def test(As):
    k=len(As); B=As[0]
    for X in As[1:]: B=add(B,X)
    cs=[c(X) for X in As]; cb=c(B); E=(1+cb)*sum(map(diam,As))
    u=[(1+x)*diam(X)/2 for x,X in zip(cs,As)]
    for m in range(1,2**k):
        T=[j for j in range(k) if m>>j&1]
        assert sum(u[j] for j in T)<=(1-F(1,2**len(T)))*E
    S=sum(2**j*x for j,x in enumerate(sorted(map(r,cs))))
    assert 2**k*sum(map(diam,As))<=E*(2**k-1+S)
    w=cand(cs); assert cb>=w
    return cb==w and w>0
# exhaustive: all finite sets with minimum 0 inside {0..n}
def sets(n): return [norm([(0,0)]+[(i,i) for i in range(1,n+1) if m>>(i-1)&1]) for m in range(2**n)]
for k,n in ((1,8),(2,6),(3,4),(4,3)):
    N=e=0
    for As in itertools.combinations_with_replacement(sets(n),k): N+=1; e+=test(As)
    print("exhaustive finite sets k",k,"in 0..",n,":",N,"tuples ok, equality with positive value",e)
def rnd(scale):
    x=0;I=[]
    for _ in range(random.randint(1,4)):
        l=random.choice([0,0,1,2,3]); I.append((x,x+l)); x+=l+random.choice([1,2,5,12])*scale
    return norm(I)
N=e=0
for _ in range(15000):
    k=random.randint(2,5); N+=1; e+=test([rnd(random.choice([1,2,4,8,16])) for _ in range(k)])
print("random unions of intervals:",N,"ok, equalities",e)
# attainment
vals=[F(0),F(1,3),F(1,2),F(4,5),F(9,10),F(99,100),F(1)]; N=0
for k in range(1,6):
    for cs in itertools.combinations_with_replacement(vals,k):
        rs=sorted(map(r,cs)); As=[norm([(0,2**j*x),(2**j,2**j+2**j*x)]) for j,x in enumerate(rs)]
        assert sorted(map(c,As))==sorted(cs); B=As[0]
        for X in As[1:]: B=add(B,X)
        S=sum(2**j*x for j,x in enumerate(rs)); assert B==norm([(i,i+S) for i in range(2**k)])
        assert c(B)==cand(cs); N+=1
print("attainment:",N,"parameter tuples ok, k<=5")
