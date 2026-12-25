"""Independent recheck of the counterexample to Conj. 6.2 of arXiv:2404.10870.
Words are reduced tuples of nonzero ints: 1=a, 2=b (second factor: 1=c, 2=d), negative = inverse."""
import itertools, random
from fractions import Fraction
def mul(u,v):
    u=list(u)
    for x in v:
        if u and u[-1]==-x: u.pop()
        else: u.append(x)
    return tuple(u)
inv=lambda u: tuple(-x for x in reversed(u))
base=[((1,),()),((1,1),(1,)),((2,),()),((1,2),(2,))]
gens={(k,e):(b if e else (inv(b[0]),inv(b[1]))) for k,b in enumerate(base) for e in (1,0)}
gm=lambda x,s:(mul(x[0],s[0]),mul(x[1],s[1]))
gi=lambda x:(inv(x[0]),inv(x[1]))
one=((),())
# distinctness, symmetry, generation
assert len({s[0] for s in gens.values()})==8 and () not in {s[0] for s in gens.values()}
assert {gi(s) for s in gens.values()}==set(gens.values())
A,A2,B,AB=base
assert gm(gi(gm(A,A)),A2)==((),(1,)) and gm(gi(gm(A,B)),AB)==((),(2,))
# explicit flow
def pos(x):
    i=0
    for l in reversed(x):
        if abs(l)==1: i+=l
        else: break
    return i
P=lambda x: x[-1:]==(-2,)
Q=lambda x: x[-1:]==(2,)
def flow(x,k,e):
    i=pos(x)
    if k==0: return (1 if i>=0 else -1) if e else (-1 if i>=1 else 1)
    if k==1: return (1 if i>=-1 else -1) if e else (-1 if i>=1 else 1)
    if k==2: return (-1 if P(x) else 1) if e else (-1 if Q(x) else 1)
    return (-1 if P(mul(x,(1,))) else 1) if e else (-1 if Q(x) else 1)
ball=[()];layer=[()]
for _ in range(9):
    layer=[w+(l,) for w in layer for l in (1,-1,2,-2) if not w or w[-1]!=-l]; ball+=layer
hist={}
for x in ball:
    d=0
    for (k,e),s in gens.items():
        f=flow(x,k,e); d+=f
        assert abs(f)==1 and flow(mul(x,s[0]),k,1-e)==-f
    hist[d]=hist.get(d,0)+1
assert min(hist)>=4
print("flow verified on",len(ball),"words; divergence histogram",hist)
# boundary counts
def bQ(X): return sum(mul(x,s[0]) not in X for x in X for s in gens.values())
def bG(X): return sum(gm(x,s) not in X for x in X for s in gens.values())
# exhaustive: all connected sets containing 1 with n points in the quotient graph
level={frozenset([()])}
for n in range(1,6):
    print("Q exhaustive n=",n,"sets",len(level),"min boundary",min(map(bQ,level)),"bound 4n+4 =",4*n+4)
    assert min(map(bQ,level))>=4*n+4
    if n<5: level={X|{y} for X in level for x in X for s in gens.values() for y in [mul(x,s[0])] if y not in X}
random.seed(1); worst=9
for t in range(1500):
    X={one}; n=random.randint(2,60)
    while len(X)<n:
        # greedy-ish growth
        c=[gm(random.choice(list(X)),random.choice(list(gens.values()))) for _ in range(6)]
        c=[y for y in c if y not in X]
        if c: X.add(max(c,key=lambda y:sum(gm(y,s) in X for s in gens.values())))
    b=bG(X); assert b>=4*len(X); worst=min(worst,b/len(X)/8)
    u={x[0] for x in X}; assert bQ(u)>=4*len(u)+4
print("G random grown sets ok, best ratio",worst)
pw=lambda i:(1 if i>0 else -1,)*abs(i)
for n in (2,5,10,20,40,80):
    X={(pw(i),pw(j)) for i in range(n) for j in range(n)}; Y={pw(i) for i in range(n)}
    b,c=bG(X),bQ(Y); assert b<=4*n*n+8*n and c<=4*n+6
    print("n",n,"box",b,4*n*n+8*n-4,float(Fraction(b,8*n*n)),"segment",c,float(Fraction(c,8*n)))
