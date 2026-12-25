"""Independent check of the accepted rank-3 example: m01=m12=oo, m02=2 ; A has 5 roots, beta=(12,7,12)."""
from fractions import Fraction as F
import itertools
G=((1,-1,0),(-1,1,-1),(0,-1,1)); ip=lambda a,b:sum(a[i]*G[i][j]*b[j] for i in range(3) for j in range(3))
refl=lambda a,v:tuple(x-2*ip(a,v)*y for x,y in zip(v,a))
S=[(1,0,0),(0,1,0),(0,0,1)]
R=set(S);st=list(S)
while st:
    v=st.pop()
    for s in S:
        u=refl(s,v)
        if min(u)>=0 and sum(u)<=400 and u not in R:R.add(u);st.append(u)
A=[(0,0,1),(1,0,0),(2,1,2),(20,12,21),(21,12,20)];be=(12,7,12)
assert set(A)<=R and be in R and be not in A
print([[ip(a,b) for b in A] for a in A])
# all pairings are >=0, so x a+y b of norm 1 with x,y>=0 has x,y<=1: finite check inside the box
for a,b in itertools.combinations(A,2):
    g=ip(a,b); assert g>=0
    for c in R:
        if c in(a,b) or any(c[i]>a[i]+b[i] for i in range(3)):continue
        # solve c=xa+yb
        for i,j in((0,1),(0,2),(1,2)):
            D=a[i]*b[j]-a[j]*b[i]
            if D:
                x=F(c[i]*b[j]-c[j]*b[i],D);y=F(a[i]*c[j]-a[j]*c[i],D);break
        if x>=0 and y>=0 and all(x*a[k]+y*b[k]==c[k] for k in range(3)):raise SystemExit(f"not closed {a} {b} {c}")
w=S
for a in A:
    app=lambda v:tuple(sum(v[i]*w[i][k] for i in range(3)) for k in range(3))
    assert min(app(a))>=0          # l(w t_a)>l(w)
    w=[app(refl(a,s)) for s in S]
assert w==[refl(be,s) for s in S]; print("OK rank 3")
