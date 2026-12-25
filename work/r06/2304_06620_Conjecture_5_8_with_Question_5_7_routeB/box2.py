# two sets C,R in Z^d box [-N,N]^d, local clauses only. test configurations.
import sys, itertools
from pysat.solvers import Cadical153
d=int(sys.argv[1]); N=int(sys.argv[2]); conf=sys.argv[3]
P=list(itertools.product(range(-N,N+1),repeat=d))
idx={p:i for i,p in enumerate(P)}
c=lambda p:2*idx[p]+1; r=lambda p:2*idx[p]+2
ad=lambda x,y:tuple(a+b for a,b in zip(x,y)); ng=lambda x:tuple(-a for a in x)
s=Cadical153()
z=tuple([0]*d); s.add_clause([c(z)]); s.add_clause([r(z)])
for x in P:
  for y in P:
    p=ad(x,y); q=ad(x,ng(y))
    if p in idx and q in idx:
      # x in C, y in R: (p in C and p in R) or (q in C and -q in R)
      for u in (c(p),r(p)):
        for w in (c(q),r(ng(q))):
          s.add_clause([-c(x),-r(y),u,w])
E=[tuple(1 if i==j else 0 for i in range(d)) for j in range(d)]
a=E[0]; b=E[1] if d>1 else None; a2=E[2] if d>2 else None
def AC(x): return [[c(x)],[-c(ng(x))]]
def AR(x): return [[r(x)],[-r(ng(x))]]
def BC(x): return [[c(x)],[c(ng(x))]]
def BR(x): return [[r(x)],[r(ng(x))]]
cl=eval(conf)
for k in cl: s.add_clause(k)
print(conf, 'SAT' if s.solve() else 'UNSAT')
