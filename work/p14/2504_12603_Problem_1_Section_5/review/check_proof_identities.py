"""Independent recheck of the algebra behind solution.lean (exact arithmetic)."""
import itertools, random
from fractions import Fraction as Fr
import sympy as sp
C=[(1,0),(1,1),(2,0),(2,1),(3,3),(3,4)]
def D(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def P(a,u,c): return (c[0]*a[0]+c[1]*u[0], c[0]*a[1]+c[1]*u[1])
assert all(D(*t)!=0 for t in itertools.combinations(C,3)); print("20 triples of C non-collinear")
t,u1,u2,s1,s2,r1,r2,a1,a2=sp.symbols('t u1 u2 s1 s2 r1 r2 a1 a2')
u=(u1,u2);s=(s1,s2);r=(r1,r2);A=(t,t**2)
n,q,m,k=sp.symbols('n q m k'); i,j,l=[sp.symbols(f'{x}1 {x}2') for x in 'ijl']
Z=lambda e: sp.expand(e)==0
assert Z(D(*[P((a1,a2),u,c) for c in (i,j,l)])-(a1*u2-a2*u1)*D(i,j,l))
p=sp.Poly(sp.expand(D(s,r,P(A,u,(n,q)))),t)
assert p.degree()==2 and Z(p.coeff_monomial(t**2)-n*(r1-s1)) and Z(p.coeff_monomial(t)+n*(r2-s2))
p=sp.Poly(sp.expand(D(P(A,u,(n,q)),P(A,u,(m,k)),s)),t); dn,dq=m-n,k-q; K=dn*q-dq*n
assert p.degree()==2 and Z(p.coeff_monomial(t**2)+(dn*s1-K*u1)) and Z(p.coeff_monomial(t)-(dn*s2-K*u2))
q1,q2,q3=sp.symbols('q1:4'); co=(2*q3-3*q2,3*q1-q3,q2-2*q1)
assert Z(co[0]+2*co[1]+3*co[2]) and Z(co[0]*q1+co[1]*q2+co[2]*q3)
for x in itertools.product((0,1),(0,1),(3,4)):
    v=[c.subs(dict(zip((q1,q2,q3),x))) for c in co]; assert any(v); print("choice",x,"relation",v)
print("symbolic identities ok")
# finite run of the two extension steps on rational data (several directions)
random.seed(1); R=lambda: Fr(random.randint(-999,999),random.randint(1,97))
def good(S): return (0,0) not in S and all(D(*x)!=0 for x in itertools.combinations(S,3))
S=[]
for d in [(1,0),(0,1),(1,1),(2,-3),(5,1)]:
    p=(R(),R()); on=[x for x in S if D(p,(p[0]+d[0],p[1]+d[1]),x)==0]
    while len(on)<2:
        w=R(); z=(p[0]+w*d[0],p[1]+w*d[1])
        if z not in S and good(S+[z]): S.append(z); on.append(z)
    while True:
        lam,w=R(),R(); uu=(lam*d[0],lam*d[1]); N=[P((w,w*w),uu,c) for c in C]
        if lam and len(set(S+N))==len(S)+6 and good(S+N): S+=N; break
print("finite run: good set of",len(S),"points, 5 lines and 5 directions")
