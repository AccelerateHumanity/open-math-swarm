# single set S in Z^2, only constraints with x,y,x+y,x-y all in a box; find forced membership
import sys, itertools
from pysat.solvers import Cadical153, Glucose4
N=int(sys.argv[1]); mode=sys.argv[2]
P=[(i,j) for i in range(-N,N+1) for j in range(-N,N+1)]
v={p:i+1 for i,p in enumerate(P)}
ad=lambda x,y:(x[0]+y[0],x[1]+y[1]); ng=lambda x:(-x[0],-x[1])
s=Glucose4()
A=lambda p:[[v[p]],[-v[ng(p)]]]
s.add_clause([v[(0,0)]])
for x in P:
  for y in P:
    p=ad(x,y);q=ad(x,ng(y))
    if p in v and q in v:
      s.add_clause([-v[x],-v[y],v[p],v[q]]); s.add_clause([-v[x],-v[y],v[p],v[ng(q)]])
a,b=(1,0),(0,1)
for c in A(a)+A(b): s.add_clause(c)
if mode=='i':
  for c in A((1,1)): s.add_clause(c)
if mode=='ii':  # no A+A in A
  for x in P:
    for y in P:
      p=ad(x,y)
      if p in v: # not (x in A, y in A, p in A)
        s.add_clause([-v[x],v[ng(x)],-v[y],v[ng(y)],-v[p],v[ng(p)]])
if 'd' in sys.argv:
  for x in P:
    p=ad(x,x)
    if p in v and x!=(0,0): s.add_clause([-v[x],v[ng(x)],-v[p],v[ng(p)]])
for z in sys.argv:
  if z[0]=='x': s.add_clause([-v[eval(z[1:])]])
  if z[0]=='y': s.add_clause([v[eval(z[1:])]])
  if z[0]=='A':
    for c in A(eval(z[1:])): s.add_clause(c)
print('sat',s.solve())
if s.solve():
  M=min(N,int(sys.argv[3]))
  for j in range(M,-M-1,-1):
    r=''
    for i in range(-M,M+1):
      p=(i,j); c1=s.solve(assumptions=[v[p]]); c0=s.solve(assumptions=[-v[p]]); cb=s.solve(assumptions=[v[p],v[ng(p)]]); ca=s.solve(assumptions=[v[p],-v[ng(p)]])
      r+=' ?' if c1 and c0 else ((' #' if ca and cb else ' A' if ca else ' B') if c1 else ' .')
    print(r)
