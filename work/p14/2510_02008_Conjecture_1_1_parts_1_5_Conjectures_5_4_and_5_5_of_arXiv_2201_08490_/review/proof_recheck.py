"""Independent exact recheck of the key facts in solution.lean (sympy, mostly exact arithmetic).
f_n is computed here from the determinant for small n and from the recurrence afterwards."""
import sympy as sp
from sympy import Rational as Q
z,s,w,r,x,y,A,B,C,D,E,F=sp.symbols('z s w r x y A B C D E F')
def poly(N):
    f=[sp.Poly(1,z),sp.Poly(-z,z)]
    while len(f)<=N: f.append(sp.Poly(-z,z)*f[-1]-f[-2])
    return f
N=60; f=poly(N); fib=[sp.fibonacci(k) for k in range(N+3)]
for n in range(1,9):
    M=sp.Matrix(n,n,lambda i,j:-z if i==j else int(abs(i-j)==1))
    assert sp.expand(M.det(method='berkowitz')-f[n].as_expr())==0
print('determinant = recurrence for n<=8')
# exact root facts for each n: squarefree, real root count, location of real roots
for n in range(1,N+1):
    g=f[n]-fib[n+1]
    assert sp.gcd(g,g.diff(z)).degree()==0
    assert g.count_roots()==(2 if n%2==0 else 1)
    if n%2: assert g.count_roots(0,None)==0
    if n>=5: assert g.count_roots(-2,2)==0
print('distinct, real root counts, sign, none in [-2,2] for n>=5: exact for n<=',N)
# identities (A), Fibonacci polynomial closed form
G=[sp.Integer(0),sp.Integer(1)]
for m in range(12): G.append(sp.expand(z*G[-1]+G[-2]))
for n in range(0,11):
    m=n+1
    assert sp.simplify(f[n].as_expr().subs(z,w+1/w)*(w-1/w)-(-1)**n*(w**m-w**-m))==0
    assert sp.simplify(G[m].subs(z,r-1/r)*(r+1/r)-(r**m-(-1)**m*r**-m))==0
print('closed forms ok for n<=10')
# n=8
P=z**3-8*z**2+23*z-33
assert sp.expand(f[8].as_expr()-34-(z**2+1)*P.subs(z,z**2))==0
h=-3*s**4-2*s**3+153*s**2-360*s-28
Ps=P.subs(z,s)
print('Bezout constant',sp.expand((155403*s**3+790164*s**2-4449635*s-871109)*Ps+(51801*s**2-185554*s+366661)*h),
      ' |resultant|',abs(sp.resultant(Ps,h,s)))
assert sp.expand(((3*s-8)+(4-s/2)*(1+s))**2-(1+s)**2*(s**2-8*s+23)-h/4)==0
assert sp.Poly(Ps,s).count_roots(4,5)==1 and sp.Poly(Ps,s).count_roots()==1
# conics through R_n: rank of the evaluation matrix at 60 digits, n<=12
import mpmath as mp
mp.mp.dps=60
for n in range(5,13):
    g=f[n]-fib[n+1]
    R=mp.polyroots([mp.mpf(int(c)) for c in g.all_coeffs()],maxsteps=1000,extraprec=400)
    M=mp.matrix([[a.real**2,a.real*a.imag,a.imag**2,a.real,a.imag,1] for a in map(mp.mpc,R)])
    ev=mp.eigsy(M.T*M,eigvals_only=True)
    print(n,'small eigenvalues of M^T M',[mp.nstr(e,4) for e in list(ev)[:2]],
          'max x^2/5+y^2',mp.nstr(max(a.real**2/5+a.imag**2 for a in map(mp.mpc,R)),10))
