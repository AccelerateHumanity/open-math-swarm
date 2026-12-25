# free rank-2 box: x,d ; S contains x,-x,d,-d,x+d,x+2d, not -(x+d),-(x+2d)
import sys
from pysat.solvers import Cadical153
A,B,m=map(int,sys.argv[1:4])
v={};
for a in range(-A,A+1):
    for b in range(-B,B+1): v[a,b]=len(v)+1
s=Cadical153()
inb=lambda p:p in v
add=lambda p,q:(p[0]+q[0],p[1]+q[1]); neg=lambda p:(-p[0],-p[1])
for p in v:
    # key lemma: p in S, -p not in S => kp not in S (k>=2)
    k=2
    while (k*p[0],k*p[1]) in v and p!=(0,0): s.add_clause([-v[p],v[neg(p)],-v[k*p[0],k*p[1]]]); k+=1
    for q in v:
        P=add(p,q);D=add(p,neg(q))
        if not inb(P) or not inb(D): continue
        s.add_clause([-v[p],-v[q],v[P],v[D]]); s.add_clause([-v[p],-v[q],v[P],v[neg(D)]])
        s.add_clause([-v[p],v[neg(p)],-v[q],v[neg(q)],-v[P]])
for p in [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,2)]: s.add_clause([v[p]])
for p in [(-1,-1),(-1,-2)]: s.add_clause([-v[p]])
if m: s.add_clause([-v[0,m]])
r=s.solve(); print(A,B,m,r)
if r:
    M=set(x for x in s.get_model() if x>0)
    for a in range(A,-A-1,-1): print("%3d "%a+''.join('#' if v[a,b] in M else '.' for b in range(-B,B+1)))
