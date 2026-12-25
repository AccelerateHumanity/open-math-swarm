"""Exact check of d_pi(hexagon, square) <= 1.21, and a numerical look at the lower bound for d_BM."""
from fractions import Fraction as F
import random
sq=[(1,1),(-1,1),(-1,-1),(1,-1)]
hx=[(1,1),(0,1),(-1,0),(-1,-1),(0,-1),(1,0)]          # both counterclockwise
def P(k,c,x):
    d=1+k*(x[0]+x[1]); assert d>0
    return (c*(x[0]+1)/d, c*(x[1]+1)/d)
A=[P(F(5,11),F(1),x) for x in sq]; B=[P(F(10,21),F(121,105),x) for x in hx]
def inside(p,V):                                        # V convex, counterclockwise
    return all((b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])>=0 for a,b in zip(V,V[1:]+V[:1]))
def ccw(V): return all((b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0])>0 for a,b,c in zip(V,V[1:]+V[:1],V[2:]+V[:2]))
assert ccw(A) and ccw(B)
assert all(inside(p,B) for p in A)                      # Phi(D) in Psi(C)
l=F(121,100); lA=[(l*x,l*y) for x,y in A]
assert all(inside(p,lA) for p in B)                     # Psi(C) in 1.21 Phi(D)
print("Phi(D) =",[tuple(map(str,p)) for p in A]); print("Psi(C) =",[tuple(map(str,p)) for p in B])
print("inclusions with ratio 1.21: exact check passed")
# random linear maps (enough for 0-symmetric bodies): smallest ratio, should approach 3/2 and never go below sqrt 2
def ratio(m):
    a,b,c,d=m; D=a*d-b*c
    if abs(D)<1e-9: return 9e9
    out=max(max(abs(a*x+b*y),abs(c*x+d*y)) for x,y in hx)
    inn=0
    for x,y in sq:
        s=(d*x-b*y)/D; t=(-c*x+a*y)/D; inn=max(inn,abs(s),abs(t),abs(s-t))
    return out*inn
random.seed(1); best=9e9
for _ in range(60):
    m=[random.gauss(0,1) for _ in range(4)]; r=ratio(m); h=.5
    while h>1e-7:
        for _ in range(60):
            n=[x+h*random.gauss(0,1) for x in m]; q=ratio(n)
            if q<r: m,r=n,q; break
        else: h/=2
    best=min(best,r)
print("numerical d_BM(hexagon, square) ~",best); assert best>2**.5
