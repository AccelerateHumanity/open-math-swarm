"""Exact check: x0 is a vertex of P_CM(6,5), and x0 minus arc 35 is still feasible."""
from fractions import Fraction as F
from itertools import combinations
import sympy as sp
n=6; TERM={0,1,2,3,4}; ST={5}; root=0
A=[(i,j) for i in range(n) for j in range(n) if i!=j]
S=[(0,1),(0,5),(1,4),(2,3),(3,5),(4,2),(5,1),(5,2),(5,3),(5,4)]
x={a:F(1,2) if a in S else F(0) for a in A}
def rows():
    """constraints (name, coefficient dict, rhs) meaning coeff.x >= rhs"""
    for k in range(1,n):
        for W in combinations(range(1,n),k):
            if set(W)&TERM:
                yield ('cut%s'%(W,),{a:1 for a in A if a[1] in W and a[0] not in W},1)
    yield ('inroot',{a:-1 for a in A if a[1]==root},0)
    for v in range(1,n): yield ('in%d<=1'%v,{a:-1 for a in A if a[1]==v},-1)
    for v in ST:
        d={a:-2 for a in A if a[1]==v}; d.update({a:1 for a in A if a[0]==v}); yield('steiner%d'%v,d,0)
    for a in A: yield('x%d%d>=0'%a,{a:1},0); yield('x%d%d<=1'%a,{a:-1},-1)
R=list(rows())
val=lambda d,x:sum(c*x[a] for a,c in d.items())
assert all(val(d,x)>=b for _,d,b in R); print('x0 feasible')
T=[(m,d,b) for m,d,b in R if val(d,x)==b]
print('rank of tight constraints',sp.Matrix([[d.get(a,0) for a in A] for _,d,_ in T]).rank(),'of',len(A))
print('tight, non-bound:',[m for m,_,_ in T if m[0]!='x'])
for a in S:
    y=dict(x); y[a]=F(0); ok=all(val(d,y)>=b for _,d,b in R); print('delete',a,'feasible' if ok else 'infeasible')
