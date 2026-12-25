"""Sanity check of the identities used in the proof (exact, sympy/Fractions). Not a proof by itself."""
from fractions import Fraction as F
import random, sympy as sp
# Step 1: (max(u,1/3)-u)(max(1-u,1/3)-(1-u)) = 0, on an exact grid and random rationals
t=F(1,3); us=[F(k,300) for k in range(-3000,3001)]+[F(random.randint(-10**6,10**6),random.randint(1,10**4)) for _ in range(20000)]
assert all((max(u,t)-u)*(max(1-u,t)-(1-u))==0 for u in us)
# Step 2: with ax+ty=1, b=y v(1-a), tyv=1: a+tb-1 = (tyv-1)(1-a)
a,T,y,v=sp.symbols('a t y v')
assert sp.expand(a+T*y*v*(1-a)-1-(T*y*v-1)*(1-a))==0
# Step 3
x=sp.symbols('x',real=True); c=sp.cos(sp.pi*x); s=sp.sin(sp.pi*x)
assert sp.simplify(c*c+s*s-1)==0
assert (c.subs(x,0),s.subs(x,0),c.subs(x,1),s.subs(x,1))==(1,0,-1,0)
print("all checks passed;",len(us),"rational values in step 1")
