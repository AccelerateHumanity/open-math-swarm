import sympy as sp
M,u,v,t,x=sp.symbols('M u v t x',positive=True)
# series of ((M+u)^3+v)^(1/3) in 1/M
e=sp.series(((1/x+u)**3+v)**sp.Rational(1,3),x,0,7).removeO()
P=1/x+u+v/3*(x**2-2*u*x**3+3*u**2*x**4-4*u**3*x**5)-v**2/9*x**5
print("Pexp matches series to M^-5:",sp.simplify(sp.expand(e-P)).as_poly(x).degree()>=6 if sp.expand(e-P)!=0 else True, sp.expand(e-P).as_leading_term(x))
q=t+v/(3*t**2)-v**2/(9*t**5)
print("hid:",sp.simplify((t**3+v)-q**3-(2*v**3/9-v**4/(27*t**3)-(v/3-v**2/(9*t**3))**3)/t**6))
# linear combos
a=sp.symbols('a0:3');U=sp.symbols('u0:3');V=sp.symbols('v0:3')
S=lambda f:sum(f(i) for i in range(3))
he2=S(lambda i:a[i]*V[i])/3; he3=-2*S(lambda i:a[i]*V[i]*U[i])/3; he4=S(lambda i:a[i]*V[i]*U[i]**2)
he5=-4*S(lambda i:a[i]*V[i]*U[i]**3)/3-S(lambda i:a[i]*V[i]**2)/9
W3=S(lambda i:a[i]*V[i]*U[i]**3)
lc=(U[0]+U[1]+U[2])*he4+sp.Rational(3,2)*(U[0]*U[1]+U[0]*U[2]+U[1]*U[2])*he3+3*U[0]*U[1]*U[2]*he2
print("W3 combo:",sp.expand(W3-lc))
print("hQ combo:",sp.expand(S(lambda i:a[i]*V[i]**2)-(-9*he5-12*W3)))
# hD2, hD5
print(sp.simplify(1/(M+u)**2-(1/M**2-2*u/M**3+3*u**2/M**4-4*u**3/M**5)-u**4*(5*M+4*u)/(M**5*(M+u)**2)))
# general d: numeric check of claim for d=4,k=3: coefficient of M^-(2d-1)
