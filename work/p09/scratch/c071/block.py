# look for blow-up structured lower-bound colourings for a=2m+1: n0=2b-1 pattern? print a few colourings for small a
from refl import build
from pysat.solvers import Solver
import sys
a,b=int(sys.argv[1]),int(sys.argv[2]); n=((a-1)*(2*b-1))//2-1
R,cl=build(a,b,n)
s=Solver('cadical153',bootstrap_with=cl)
def red(m): return [R[e] for e in R if m[R[e]-1]>0]
s.solve(); m=s.get_model(); 
# minimise number of red edges greedily
from pysat.card import CardEnc
top=max(max(map(abs,c)) for c in cl); k=len(red(m)); best=m
while True:
    c=CardEnc.atmost(lits=list(R.values()),bound=k-1,top_id=top)
    s=Solver('cadical153',bootstrap_with=cl+c.clauses)
    if not s.solve(): break
    best=s.get_model(); k=len(red(best))
print(a,b,'n',n,'min red',k)
for i in range(n): print(' '.join('.' if j<=i else ('R' if best[R[i,j]-1]>0 else '-') for j in range(n)))
