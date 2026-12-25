import sympy as sp
x,y=sp.symbols('x y')
A=3*(189*x**6-1071*x**5+2361*x**4-2640*x**3+1656*x**2-560*x+80);B=3*(3*x-4)*(63*x**5-399*x**4+1039*x**3-1380*x**2+920*x-240);C=729*(x-2)**4*(21*x**2-35*x+15);P=x**4*(21*x**2-77*x+71)
def go(a,b,show=0):
    L=lambda t:(27*t**4-54*t**3+48*t**2-18*t+a)/t**4
    U=lambda t:(27*t**4-54*t**3+48*t**2-18*t+b)/t**4
    def st(e,name):
        nu,de=sp.fraction(sp.cancel(sp.together(e)))
        for N in range(3,60):
            if all(c>=0 for c in sp.Poly(sp.expand(nu.subs(x,y+N)),y).all_coeffs()) and all(c>=0 for c in sp.Poly(sp.expand(de.subs(x,y+N)),y).all_coeffs()): return name,N,sp.degree(nu)
        return name,None
    cu=C/L(x-2)-B; cl=C/U(x-2)-B
    return [st(cu,'cu+'),st(-cu,'cu-'),st(cl,'cl+'),st(-cl,'cl-'),
     st(U(x)-(A+cu/L(x-1))/P,'up L'),st(U(x)-(A+cu/U(x-1))/P,'up U'),
     st((A+cl/L(x-1))/P-L(x),'lo L'),st((A+cl/U(x-1))/P-L(x),'lo U'),
     st(L(x+1)**2-U(x)*U(x+2),'lc'),st(L(x+1)-U(x),'mono')]
for a,b in [(0,15),(4,11),(4,14),(6,9),(6,12),(0,20),(5,10)]: print(a,b,go(a,b))
from fractions import Fraction as Q
from math import comb
F=[sum(comb(n,k)**3 for k in range(n+1)) for n in range(200)]
S=[sum(comb(n,k)**3*F[k] for k in range(n+1)) for n in range(200)]
print([ (n,float((Q(S[n],S[n-1])-(27-Q(54,n)+Q(48,n*n)-Q(18,n**3)))*n**4)) for n in list(range(1,20))+[100,199]])
