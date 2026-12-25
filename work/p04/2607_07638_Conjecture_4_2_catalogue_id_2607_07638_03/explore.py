from math import comb,log
from fractions import Fraction as Q
import sympy as sp
N=400
F=[sum(comb(n,k)**3 for k in range(n+1)) for n in range(N+1)]
S=[sum(comb(n,k)**3*F[k] for k in range(n+1)) for n in range(N+1)]
r=[0]+[Q(S[n],S[n-1]) for n in range(1,N+1)]
print([n for n in range(1,N-1) if not r[n+2]*r[n]<r[n+1]**2], "ratio logconcave failures")
print([n for n in range(1,60) if not S[n]**2*r[n+2]**(n*(n+1))<r[n+1]**(n*(n+3))])
def rec(n,a): # a(n)..a(n-3)
    return [-n**4*(21*n**2-77*n+71),3*(189*n**6-1071*n**5+2361*n**4-2640*n**3+1656*n**2-560*n+80),-3*(3*n-4)*(63*n**5-399*n**4+1039*n**3-1380*n**2+920*n-240),729*(n-2)**4*(21*n**2-35*n+15)]
print(all(sum(c*S[n-i] for i,c in enumerate(rec(n,0)))==0 for n in range(3,N)))
# asymptotic expansion r_n = 27(1-2/n+c2/n^2+...)
x=sp.symbols('x'); cs=sp.symbols('c1:8')
def ser(sh):
    y=x/(1-sh*x); return 27*(1+sum(c*y**(i+1) for i,c in enumerate(cs)))
P=[sp.expand(sp.sympify(c.subs(sp.Symbol('n'),1/x)*x**6)) for c in rec(sp.Symbol('n'),0)]
r0,r1,r2=ser(0),ser(1),ser(2)
E=sp.series(P[0]*r0*r1*r2+P[1]*r1*r2+P[2]*r2+P[3],x,0,8).removeO()
sol={}
sols=[sol]
for i in range(1,8):
    e=sp.expand(E).coeff(x,i)
    new=[]
    for s in sols:
        ee=sp.expand(e.subs(s))
        fs=[c for c in cs if ee.has(c)]
        if not fs:
            assert ee==0; new.append(s);continue
        for z in sp.solve(ee,fs[0]): new.append({**s,fs[0]:z})
    sols=new
print(sols)
