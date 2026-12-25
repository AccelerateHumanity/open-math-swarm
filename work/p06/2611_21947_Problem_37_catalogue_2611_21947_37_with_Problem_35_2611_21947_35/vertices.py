# Q = {u : width of u over C <= 1}, scaled by 2.  Vertices of Q, orbit info, det table.
from fractions import Fraction as F
import itertools
P=[(0,0,0),(2,0,0),(0,2,0),(0,0,2),(1,-1,0),(0,-1,1)]
sub=lambda a,b:tuple(x-y for x,y in zip(a,b)); dot=lambda a,b:sum(x*y for x,y in zip(a,b))
cr=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
D=[sub(a,b) for a,b in itertools.permutations(P,2)]
V=set()
for a,b,c in itertools.combinations(D,3):
    d=dot(cr(a,b),c)
    if d==0: continue
    n=[cr(b,c),cr(c,a),cr(a,b)]
    u=tuple(F(sum(n[i][k] for i in range(3)),d) for k in range(3))
    if all(dot(u,e)<=1 for e in D): V.add(u)
W=sorted({tuple(2*x for x in v) for v in V})
print(len(W)); 
for w in W:
    if w>tuple(-x for x in w): print([str(x) for x in w])
import collections
print(collections.Counter(str(abs(dot(cr(a,b),c))) for a,b,c in itertools.combinations([w for w in W if w>tuple(-x for x in w)],3)))
