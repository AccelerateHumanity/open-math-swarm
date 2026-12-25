"""Exact check of the counterexample to arXiv:2512.02734 Conjecture 3.1 (needs sympy)."""
import itertools, random
from fractions import Fraction as F
import sympy as sp
R=range(3)
def a(i,j,k,l):
    if (i,j)==(k,l): return F(1) if i==j else F(2) if j==(i+1)%3 else F(0)
    if (i==j and k==l) or (i==l and j==k): return F(-1,2)
    return F(0)
T=list(itertools.product(R,repeat=4))
assert all(a(i,j,k,l)==a(k,j,i,l)==a(k,l,i,j) for i,j,k,l in T)
assert all(a(i,j,k,l)<=0 for i,j,k,l in T if (i,j)!=(k,l))
assert all(2*((i,j)==(k,l))-a(i,j,k,l)>=0 for i,j,k,l in T)
x=sp.symbols('x1:4'); y=sp.symbols('y1:4')
P=sp.expand(sum(sp.Rational(a(i,j,k,l).numerator,a(i,j,k,l).denominator)*x[i]*x[k]*y[j]*y[l] for i,j,k,l in T))
C=sum(x[i]**2*y[i]**2-2*x[i]*x[(i+1)%3]*y[i]*y[(i+1)%3]+2*x[i]**2*y[(i+1)%3]**2 for i in R)
assert sp.expand(P-C)==0
for s in R:   # the identity behind nonnegativity, in its three cyclic versions
    A,B,G=[x[(s+t)%3] for t in R]; p,q,r=[y[(s+t)%3] for t in R]
    assert sp.expand(C-((A*p-B*q+G*r)**2+2*(G*p-A*r)**2+2*(B*r)**2+2*A**2*(q**2-r**2)))==0
f=sp.lambdify(x+y,C)
assert all(f(*[random.randint(-30,30) for _ in range(6)])>=0 for _ in range(200000))
e=0.05
assert 3*(1+e)-6+6*(e*(2+e))**.5<0   # strong M-tensor variant
print("all checks passed")
