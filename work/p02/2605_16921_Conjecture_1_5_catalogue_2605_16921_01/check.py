"""Sanity checks (not part of the proof) for Lambda(L)={x/h:(x,h) in L,1<=h<=3}, L a lattice in R^3, d=2.
(1) equivariance under (x,h)->(gx+hv,h);  (2) more than 8 distinct points => two of them have
their midpoint-vector in L, which gives a third point of Lambda strictly between them.
Exact rational arithmetic."""
import random, itertools
from fractions import Fraction as F
def det(a): return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
                    +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
def pts(b,N,g=((1,0),(0,1)),v=(0,0)):
    out={}
    for c in itertools.product(range(-N,N+1),repeat=3):
        x,y,h=(sum(c[i]*b[i][j] for i in range(3)) for j in range(3))
        x,y=g[0][0]*x+g[0][1]*y+h*v[0], g[1][0]*x+g[1][1]*y+h*v[1]
        if 1<=h<=3: out.setdefault((x/h,y/h),[]).append((c,h))
    return out
random.seed(1); R=lambda:F(random.randint(-997,997),500)
pairs=0; trials=0
while trials<40:
    b=[[R() for _ in range(3)] for _ in range(3)]
    if abs(det(b))<F(1,5): continue
    trials+=1
    P=pts(b,3)
    g=((F(2),F(3)),(F(1),F(2))); v=(F(5,7),F(-2,3))          # det g = 1
    Q=pts(b,3,g,v)
    assert set(Q)=={(g[0][0]*p[0]+g[0][1]*p[1]+v[0],g[1][0]*p[0]+g[1][1]*p[1]+v[1]) for p in P}
    items=[(p,c,h) for p,l in P.items() for c,h in l[:1]]
    for _ in range(50):
        if len(items)<9: break
        s=random.sample(items,9); ok=False
        for (p,c,h),(q,e,k) in itertools.combinations(s,2):
            if all((c[i]+e[i])%2==0 for i in range(3)):
                m=tuple((c[i]+e[i])//2 for i in range(3)); w=[sum(m[i]*b[i][j] for i in range(3)) for j in range(3)]
                assert 1<=w[2]<=3
                z=(w[0]/w[2],w[1]/w[2]); t=h/(h+k)
                assert z==(t*p[0]+(1-t)*q[0],t*p[1]+(1-t)*q[1]) and 0<t<1 and z not in(p,q) and z in P
                ok=True; pairs+=1
        assert ok
print("ok; lattices",trials,"collinear triples checked",pairs)
