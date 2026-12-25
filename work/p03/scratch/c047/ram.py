# distinct eigenvalue test of (2.7) of 2605.01747: find prefactor
import sympy as sp, itertools
from math import factorial
q=sp.symbols('q')
def parts(S):
    if not S: yield []; return
    a=S[0]
    for b,c in itertools.combinations(S[1:],2):
        rest=[s for s in S if s not in(a,b,c)]
        for p in parts(rest): yield [(a,b,c)]+p
def inter(p):
    n=0
    for A,B in itertools.combinations(p,2):
        for (a,b,c),(x,y,z) in ((A,B),(B,A)):
            if a<x<b<y or b<y<c<z: n+=0 if False else 1
    return n
def inter2(p):
    n=0
    for A,B in itertools.combinations(p,2):
        for (a,b,c),(x,y,z) in ((A,B),(B,A)):
            n+=(a<x<b<y)+(b<y<c<z)
    return n
for m in (1,2,3):
    R={}
    for i in range(3*m+1):
        for j in range(3*m+1-i):
            k=3*m-i-j
            t=(j+2*k)%3
            g=2*j+k if t==2 else j+2*k
            e=i*(i-1)//2+j*(j-1)//2+k*(k-1)//2-g
            assert e%3==0
            c=factorial(3*m)//factorial(i)//factorial(j)//factorial(k)
            R.setdefault((e//3),[0,0,0])[t]+=c
    assert all(v[1]==v[2] for v in R.values()), R
    rhs=sum(q**e*(v[0]-v[1]) for e,v in R.items())
    for f in (inter,inter2):
        lhs=(q-1)**(2*m)*sum(q**f(p) for p in parts(list(range(3*m))))
        # sigma = (q-1)^{2m} sum  * (Y=(3m)=1)
        print(m,f.__name__,sp.factor(sp.together(rhs/lhs)))
