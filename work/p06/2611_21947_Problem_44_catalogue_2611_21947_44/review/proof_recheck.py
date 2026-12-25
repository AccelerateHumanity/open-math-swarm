# Independent exact recheck: rational arithmetic on vertices plus symbolic identities.
from fractions import Fraction as F
from itertools import product
import sympy as sp
def psi(x,g):
    s=1+g*sum(x); assert s>0; return tuple((1+g)*t/s for t in x)
for n in range(1,9):
    V=[tuple(F(0) for _ in range(n))]+[tuple(F(int(i==j)) for i in range(n)) for j in range(n)]
    one=tuple(F(1) for _ in range(n))
    for g in (F(1,3),F(1),F(7),F(10**6)):
        lam=n*(1+g)/(1+n*g); assert lam==1+F(n-1)/(1+n*g)
        # projective map with positive denominator: image of a hull = hull of images of vertices
        assert [psi(v,g) for v in V]==V                    # Psi fixes every vertex of D, so Psi(D)=D
        w=psi(one,g); assert min(w)>=0 and sum(w)==lam      # and Psi(1..1) lies on the facet sum=lam of lam*D
    if n>=2:
        VC=V+[one]; S=lambda x:sum(x)
        fs=[lambda x:-S(x)]+[(lambda x,k=k:2*x[k]-S(x)) for k in range(n)]+[S]
        for v,f in zip(VC,fs):
            assert all(f(w)<f(v) for w in VC if w!=v)        # strict maximiser: v is extreme in C
        assert len(set(VC))==n+2 and len(set(V))==n+1
# inverse of the linear map u(t,x)=(t+g S(x),(1+g)x), as used in Lean, and its determinant
g=sp.symbols('g',positive=True)
for n in range(1,6):
    U=sp.zeros(n+1); W=sp.zeros(n+1); U[0,0]=W[0,0]=1
    for i in range(1,n+1):
        U[0,i]=g; U[i,i]=1+g; W[0,i]=-g/(1+g); W[i,i]=1/(1+g)
    assert sp.simplify(U*W-sp.eye(n+1))==sp.zeros(n+1) and sp.simplify(U.det()-(1+g)**n)==0
# segment identity: Phi(sa+(1-s)b) = (s da/dx)Phi(a)+((1-s)db/dx)Phi(b), generic 3x3 u
u=sp.Matrix(3,3,sp.symbols('u0:9')); s,a1,a2,b1,b2=sp.symbols('s a1 a2 b1 b2')
A=sp.Matrix([1,a1,a2]);B=sp.Matrix([1,b1,b2]);X=s*A+(1-s)*B
d=lambda P:(u*P)[0]; ph=lambda P:(u*P)[1:,0]/d(P)
assert sp.simplify(ph(X)-(s*d(A)/d(X))*ph(A)-((1-s)*d(B)/d(X))*ph(B))==sp.zeros(2,1)
assert sp.simplify(s*d(A)/d(X)+(1-s)*d(B)/d(X)-1)==0
print("all checks passed")
