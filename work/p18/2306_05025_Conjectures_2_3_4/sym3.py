from sympy import *
a,b,c,d,X,Y,x=symbols('a b c d X Y x')
A = a**2*b**2*(d+1)**2 - 2*a*b*(2*b**4+b**2*c*(d+1)-(d+1)**3) + b**4*(c**2-4*(2*d+1)) - 2*b**2*c*(d+1)**2 + (d+1)**4
Bc= 2*(a**2*b**2*(d+1) + a*b*(3*(d+1)**2-b**2*c) - 2*(b**4+b**2*c*(d+1)-(d+1)**3))
Cc= a**2*b**2 + 6*a*b*(d+1) - 2*(b**2*c-3*(d+1)**2)
Dc= 2*(a*b+2*(d+1))
Fc= -(a*b*(d+1)+2*b**4-b**2*c+(d+1)**2); Gc=2*(b**4-d-1)-a*b
R = A*x**4+Bc*x**3+Cc*x**2+Dc*x+1
ustar = a*b*(d+1)-b**2*c+(d+1)**2
cur = Y**2+a*X*Y+b*Y-(X**3+c*X**2+d*X)
def redexpr(e):
    e=cancel(together(expand(e))); n,dn=fraction(e)
    n=rem(Poly(expand(n),Y),Poly(cur,Y)).as_expr()
    n=rem(Poly(expand(n),X),Poly(cur,X)).as_expr()
    return cancel(expand(n)/dn)
def redpoly(e):   # e polynomial in x with coeffs rational in X,Y
    p=Poly(expand(e),x)
    return [simplify(redexpr(co)) for co in p.all_coeffs()]
def pk(Xv,Yv,lamv=None):
    lam = Yv/Xv if lamv is None else lamv
    u = ustar-2*b**2*Xv
    al = b*lam-(d+1)
    k = Dc+2*al
    return 1+Rational(1,2)*Dc*x+u*x**2, k, al
def addP(Xv,Yv,lamv=None):
    lam = Yv/Xv if lamv is None else lamv
    Xp = lam**2+a*lam-c-Xv; Yp=-(lam+a)*Xp-b
    return simplify(Xp), simplify(Yp)
# generic Q
p,k,al = pk(X,Y)
Xp,Yp = addP(X,Y)
pp,kp,alp = pk(Xp,Yp)
print("I' :",redpoly(expand(pp**2-R + b**2*Xp*x**2*(2+k*x)*(2+kp*x))))
print("II':",redpoly(expand(p+pp-(1-al*x)*(2+k*x))))
# base Q=P=(0,0), lam=d/b
lam0=d/b
p0,k0,al0 = pk(S(0),S(0),lam0)
X2,Y2 = addP(S(0),S(0),lam0)
p2,k2,al2 = pk(X2,Y2)
print('al0 =',simplify(al0),' k0=',simplify(k0))
print("I'@P:",[simplify(t) for t in Poly(expand(p2**2-R + b**2*X2*x**2*(2+k0*x)*(2+k2*x)),x).all_coeffs()])
print("II'@P:",[simplify(t) for t in Poly(expand(p0+p2-(1-al0*x)*(2+k0*x)),x).all_coeffs()])
# base C1: 1 - x - x^2 T_P = 1/g,  T_P=(2+k0 x)/(p0+S), g=2b^4 x/(S+F x^2+G x-1)
Ssym=symbols('S')
lhs = (1-x)*(p0+Ssym)-x**2*(2+k0*x)      # numerator over (p0+S)
# 1/g = (S+F x^2+G x -1)/(2 b^4 x)
# identity: lhs*2b^4 x = (S+Fx^2+Gx-1)*(p0+S)
diff = expand(lhs*2*b**4*x - (Ssym+Fc*x**2+Gc*x-1)*(p0+Ssym))
diff = expand(diff.subs(Ssym**2, R))
print('C1:',[simplify(t) for t in Poly(expand(diff),x).all_coeffs()], ' (as poly in x, coeffs may contain S)')
# Somos identity: x(Q+P) x(Q)^2 x(Q-P) = -b^2 x(Q) + abd-b^2c+d^2
lamm = Y/X
Xm = lamm**2+a*lamm-c-X   # same X3 for Q-P? Q-P = Q + (-P), -P=(0,-b)
lam2 = (Y+b)/X            # slope through (0,-b) and (X,Y)
Xm2 = lam2**2+a*lam2-c-X
print('Q-P x:',redexpr(expand(Xp*X**2*Xm2 + b**2*X - (a*b*d-b**2*c+d**2))))
