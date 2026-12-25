# Exact checks that the counterexample is the paper's object.
from sympy import *
from itertools import permutations
x=symbols('x0:3');y=symbols('y0:3');V=x+y
P=expand(Rational(9,8)*(sum(t*t for t in x)*sum(t*t for t in y)-Rational(1,9)*sum(x)**2*sum(y)**2))
p=Poly(P,*V)
print("support bidegrees",{(sum(m[:3]),sum(m[3:])) for m in p.monoms()})
print("symmetric",all(expand(P.subs(dict(zip(x,s)),simultaneous=True)-P)==0 for s in permutations(x)) and all(expand(P.subs(dict(zip(y,s)),simultaneous=True)-P)==0 for s in permutations(y)))
for n,m in [("x0^2y0^2",(2,0,0,2,0,0)),("x0x1y0^2",(1,1,0,2,0,0)),("x0^2y0y1",(2,0,0,1,1,0)),("x0x1y0y1",(1,1,0,1,1,0))]: print(n,p.nth(*m))
# orthogonal change of variables and six-square identity
B=Matrix([[1/sqrt(3)]*3,[1/sqrt(2),-1/sqrt(2),0],[1/sqrt(6),1/sqrt(6),-2/sqrt(6)]])
print("orthogonal",simplify(B*B.T)==eye(3))
X=B*Matrix(x);Y=B*Matrix(y)
six=(X[0]*Y[1])**2+(X[0]*Y[2])**2+(X[1]*Y[0]-X[2]*Y[1])**2+(X[2]*Y[0]+X[1]*Y[1])**2+(X[1]*Y[2])**2+(X[2]*Y[2])**2
print("six squares identity",simplify(expand(Rational(9,8)*six-P))==0)
