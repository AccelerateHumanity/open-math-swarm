from sympy import *
a,b,c,d,X,Y,x=symbols('a b c d X Y x')
A = a**2*b**2*(d+1)**2 - 2*a*b*(2*b**4+b**2*c*(d+1)-(d+1)**3) + b**4*(c**2-4*(2*d+1)) - 2*b**2*c*(d+1)**2 + (d+1)**4
B = 2*(a**2*b**2*(d+1) + a*b*(3*(d+1)**2-b**2*c) - 2*(b**4+b**2*c*(d+1)-(d+1)**3))
C = a**2*b**2 + 6*a*b*(d+1) - 2*(b**2*c-3*(d+1)**2)
D = 2*(a*b+2*(d+1))
ustar = Rational(1,2)*(C - D**2/4)
print('ustar=',factor(expand(ustar)))
u = ustar - 2*b**2*X
v = -2*b**2*X
disc = expand((D*u-B)**2 - 8*(u**2-A)*v)
# reduce mod curve: X^3 = Y^2+aXY+bY-cX^2-dX
cur = Y**2+a*X*Y+b*Y-(X**3+c*X**2+d*X)
r = rem(Poly(disc,X), Poly(cur,X)).as_expr()
r = expand(r)
print('deg in X:',Poly(disc,X).degree())
print('disc mod curve =',factor(r))
