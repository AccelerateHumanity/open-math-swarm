"""Independent check of the counterexample in E8 (standard library, exact integers, Bourbaki numbering)."""
from fractions import Fraction as Q
import itertools, sys
n=8; edges=[(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]
C=[[2 if i==j else (-1 if (i+1,j+1) in edges or (j+1,i+1) in edges else 0) for j in range(n)] for i in range(n)]
ip=lambda x,y:sum(x[i]*C[i][j]*y[j] for i in range(n) for j in range(n))
R={tuple(int(i==j) for j in range(n)) for i in range(n)}; todo=list(R)
refl=lambda a,x:tuple(u-ip(a,x)*w for u,w in zip(x,a))
simple=[tuple(int(i==j) for j in range(n)) for i in range(n)]
while todo:
    x=todo.pop()
    for a in simple:
        y=refl(a,x)
        if y not in R: R.add(y); todo.append(y)
assert len(R)==240
pos=[x for x in R if min(x)>=0]; assert len(pos)==120
path=[tuple(map(int,w)) for w in "11121111 01122111 12232211 12232221 11222211 11122221 11232221 11222221 12233221 22343221 22344321 12343221 12343321 12354321 23465431".split()]
theta=(2,3,4,6,5,4,3,2)
A=set(path); assert len(A)==15 and A<=set(pos) and theta in pos and theta not in A
# 2-closed, straight from the definition: solve a*x+b*y=r exactly for each pair x,y in A and positive root r
for x,y in itertools.combinations(A,2):
    for r in pos:
        i,j=next((i,j) for i in range(n) for j in range(i) if x[i]*y[j]-x[j]*y[i])
        d=x[i]*y[j]-x[j]*y[i]; a=Q(r[i]*y[j]-r[j]*y[i],d); b=Q(x[i]*r[j]-x[j]*r[i],d)
        if a>=0 and b>=0 and all(a*x[k]+b*y[k]==r[k] for k in range(n)): assert r in A
# w = t_1...t_r stored by images of simple roots; w(sum c_i a_i)=sum c_i w(a_i)
app=lambda w,x:tuple(sum(x[i]*w[i][k] for i in range(n)) for k in range(n))
length=lambda w:sum(min(app(w,x))<0 for x in pos)
w=list(simple); L=[0]
for a in path:
    w=[app(w,refl(a,s)) for s in simple]; L.append(length(w))
print("lengths",L); assert all(x<y for x,y in zip(L,L[1:]))
assert w==[refl(theta,s) for s in simple]
print("pairings",sorted(ip(x,y) for x,y in itertools.combinations(path,2)).__repr__()[:60]); print("OK: s_theta in br(A), theta not in A = cl(A)")
