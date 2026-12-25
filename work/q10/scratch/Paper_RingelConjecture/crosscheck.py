"""Independent recomputation for g=(0,0,1,1), ge=(0,0,0,0), n=4 (arXiv:2409.01981v2, Lemma 4.3), written with
explicit formulas and explicit products of Lagrange factors in rational arithmetic."""
from fractions import Fraction as F
from itertools import permutations, product
# depth: 0,1,2,2.  e0=0 (loop), e1=x1-x0, e2=x1-x2, e3=x1-x3   [ (-1)^d (x_g(v)-x_v) ]
e=[lambda x:0, lambda x:x[1]-x[0], lambda x:x[1]-x[2], lambda x:x[1]-x[3]]
Phi=[s for s in permutations(range(4)) if sorted([0,s[1]-s[0],s[2]-s[0],s[3]-s[0]])==[0,1,2,3]]  # ge: star, -(x0-xv)
print("Phi",Phi)
# factors: (boxed, other, vars boxed, vars other)
fac=[]
for v in (2,3):
    fac.append((lambda x,v=v:e[v](x), lambda x:-e[1](x), {1,v},{0,1}))                    # u=0: ev-0 ; 0-e1
    fac.append((lambda x,v=v:e[v](x)-e[1](x), lambda x:e[1](x), {0,v},{0,1}))              # u=1: x0-xv ; 2e1-e1
    for i in (1,2,3): fac.append((lambda x,v=v,i=i:e[v](x)+i, lambda x,i=i:-2*i-e[1](x), {1,v},{0,1}))
def common(x):
    r=1
    for i in range(4):
        for j in range(i+1,4): r*=x[j]-x[i]
    r*=e[1](x)-e[0](x); r*=e[3](x)-e[2](x)
    for v in (0,1):
        for i in (1,2,3): r*=e[v](x)+i
    return r*(-1)**(1+4+6)
def lag(s,x,vs):
    r=F(1)
    for i in vs:
        for j in range(4):
            if j!=s[i]: r*=F(x[i]-j,s[i]-j)
    return r
h=(0,1,2,3); R=RQ=0
for ch in product((0,1),repeat=10):
    if all(ch): continue
    vs=set()
    for f,c in zip(fac,ch): vs|= f[2] if c else f[3]
    def Q(x):
        r=1
        for f,c in zip(fac,ch): r*=f[0](x) if c else f[1](x)
        return r
    R+=common(h)*Q(h); RQ+=sum(common(s)*Q(s)*lag(s,h,vs) for s in Phi)
print("at",h,"R =",R,"R_Q =",RQ)
