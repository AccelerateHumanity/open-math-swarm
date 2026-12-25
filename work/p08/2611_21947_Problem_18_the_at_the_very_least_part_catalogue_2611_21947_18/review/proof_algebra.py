"""Independent recheck (sympy, exact) of the algebra behind Theorem 1.
1. the four gradient equations imply the six vanishing moments (exact linear algebra);
2. the six moment equations with det != 0 have no solution, even over C, for weights 1,2,3,4;
   the same computation with weights 1,1,1,1 and 1,1,2,2 as a control."""
from sympy import *
S=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
# 1. gradient component e at s: sum c (s.X)^3 X_e = 27 s_e. As a polynomial identity in one row X=(x,y,z):
x,y,z=symbols('x y z')
polys=[];rhs=[]
for s in S:
    for e in range(3):
        polys.append(Poly((s[0]*x+s[1]*y+s[2]*z)**3*(x,y,z)[e],x,y,z)); rhs.append(27*s[e])
mons=sorted({m for p in polys for m in p.monoms()})
A=Matrix([[p.coeff_monomial(m) for p in polys] for m in mons])
for name,t in dict(xy3=x*y**3,xy2z=x*y**2*z,xyz2=x*y*z**2,xz3=x*z**3,x3y=x**3*y,x3z=x**3*z,x2yz=x**2*y*z,x4=x**4,x2y2=x**2*y**2).items():
    b=Matrix([Poly(t,x,y,z).coeff_monomial(m) for m in mons])
    try:
        sol,par=A.gauss_jordan_solve(b); sol=sol.subs({p:0 for p in par})
        print('moment',name,'determined, value',sum(sol[i]*rhs[i] for i in range(12)))
    except ValueError: print('moment',name,'not determined by the gradient equations')
# 2. GL2 acts on (y,z); two of the vectors v1,v2,v3 are independent when det != 0, so make them e1,e2.
x1,x2,x3,a,b,t=symbols('x1 x2 x3 a b t')
def test(c):
    out=[]
    for (j,k,l) in ((0,1,2),(0,2,1),(1,2,0)):
        v=[None]*3; v[j]=(1,0); v[k]=(0,1); v[l]=(a,b)
        X=[(xx,)+tuple(vv) for xx,vv in zip((x1,x2,x3),v)]
        det=Matrix(X).det()
        X.append(tuple(sum(r[i] for r in X) for i in range(3)))
        m=lambda p,q,r: expand(sum(ck*R[0]**p*R[1]**q*R[2]**r for ck,R in zip(c,X)))
        I=[m(1,3,0),m(1,2,1),m(1,1,2),m(1,0,3),m(3,1,0),m(3,0,1),expand(t*det-1)]
        G=groebner(I,t,x1,x2,x3,a,b,order='grevlex',domain=QQ)
        out.append('no solution' if G.exprs==[1] else 'solutions exist over C')
    return out
for c in ((1,2,3,4),(1,1,1,1),(1,1,2,2)): print('weights',c,test(c),flush=True)
