"""Independent recheck of Part A (counterexample on [0,1]).
1-2: symbolic identities.  3: exact rational run of the actual composition f_n o ... o f_1
with a finite list of parameters q_0..q_9.  4: exact Lipschitz test on a rational grid."""
from fractions import Fraction as Q
import sympy as sp, random
r,s,t,x,y=sp.symbols('r s t x y',positive=True)
G=lambda t,x:t*x/(1-x+t*x)
assert sp.simplify(G(r,G(s,x))-G(r*s,x))==0
assert sp.simplify(G(t,x)-G(t,y)-t*(x-y)/((1-x+t*x)*(1-y+t*y)))==0
assert sp.simplify(G(y*(1-x)/(x*(1-y)),x)-y)==0
assert sp.expand((1+t)**2/9*sp.Rational(9,4)-t-(t-1)**2/4)==0
assert sp.expand(1-x+t*x-(1+t)/3-((sp.Rational(2,3)-x)+t*(x-sp.Rational(1,3))))==0
random.seed(1)
q=[Q(random.randint(1,50),random.randint(1,50)) for _ in range(12)]
v2=lambda n:(n&-n).bit_length()-1
T=lambda n:Q(1) if n==0 else q[v2(n)]
N=2047
pts=[Q(0),Q(1),Q(1,2),Q(1,3),Q(2,3),Q(5,7),Q(1,100)]
cur=pts[:]
for n in range(1,N+1):
    cur=[G(T(n)/T(n-1),c) for c in cur]
    assert cur==[G(T(n),p) for p in pts]; assert cur[0]==0
for j in range(8):
    M=2**(j+1)
    for i in range(1,N-M):
        assert any(v2(n)==j for n in range(i,i+M+1))
grid=[Q(1,3)+Q(k,60) for k in range(21)]
best=0
for t_ in [Q(a,b) for a in range(1,40) for b in range(1,40)]:
    for a in grid:
        for b in grid:
            if a<b: best=max(best,(G(t_,b)-G(t_,a))/(b-a))
assert best<=Q(9,4)
print("all checks passed; largest Lipschitz quotient seen",float(best))
