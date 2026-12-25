"""Independent exact check, from the paper's formulas (81), (82), of the counterexample to Problem 43,
with (81) evaluated as u(1,x)/<u(1,x),e0> from 3x3 matrices, plus paper-only Theorem 2 numerically."""
import itertools
from fractions import Fraction as F
def U(k,c): return [[F(1),k,k],[c,c,F(0)],[c,F(0),c]]
def det(m): return sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))
def ap(u,x):
    v=[r[0]+r[1]*x[0]+r[2]*x[1] for r in u]; assert v[0]>0; return (v[1]/v[0],v[2]/v[0])
D=[(1,1),(-1,1),(-1,-1),(1,-1)]; C=[(1,1),(0,1),(-1,0),(-1,-1),(0,-1),(1,0)]
# vertices of C from its inequalities
H=[(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]; V=set()
for a,b in itertools.combinations(H,2):
    d=a[0]*b[1]-a[1]*b[0]
    if d:
        p=(F(b[1]-a[1],d),F(a[0]-b[0],d))
        if all(h[0]*p[0]+h[1]*p[1]<=1 for h in H): V.add(p)
assert V=={(F(x),F(y)) for x,y in C}
up,us=U(F(5,11),F(1)),U(F(10,21),F(121,105))
for u in(up,us): assert det(u)!=0 and u[0][0]==1
def ins(p,V): return all((b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])>=0 for a,b in zip(V,V[1:]+V[:1]))
A=[ap(up,x) for x in D]; B=[ap(us,x) for x in C]; l=F(121,100)
assert all(ins(p,B) for p in A) and all(ins(p,[(l*x,l*y) for x,y in A]) for p in B)
assert l*l<2
print("Phi(D) in Psi(C) in 1.21 Phi(D): exact OK; 1.21^2 =",l*l,"< 2")
