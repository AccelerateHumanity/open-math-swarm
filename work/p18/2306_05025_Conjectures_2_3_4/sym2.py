from sympy import *
a,b,c,d,X,Y,x=symbols('a b c d X Y x')
A = a**2*b**2*(d+1)**2 - 2*a*b*(2*b**4+b**2*c*(d+1)-(d+1)**3) + b**4*(c**2-4*(2*d+1)) - 2*b**2*c*(d+1)**2 + (d+1)**4
B = 2*(a**2*b**2*(d+1) + a*b*(3*(d+1)**2-b**2*c) - 2*(b**4+b**2*c*(d+1)-(d+1)**3))
C = a**2*b**2 + 6*a*b*(d+1) - 2*(b**2*c-3*(d+1)**2)
D = 2*(a*b+2*(d+1))
ustar = a*b*(d+1)-b**2*c+(d+1)**2
cur = Y**2+a*X*Y+b*Y-(X**3+c*X**2+d*X)
def red(e):
    e=together(expand(e)); n,dn=fraction(e)
    n=rem(Poly(expand(n),Y),Poly(cur,Y)).as_expr()
    n=rem(Poly(expand(n),X),Poly(cur,X)).as_expr()
    return simplify(cancel(expand(n)/dn))
U=lambda Xv: ustar-2*b**2*Xv
V=lambda Xv: -2*b**2*Xv
W=lambda Xv,Yv: (D*U(Xv)-B)/4 + b**3*(a*Xv+2*Yv+b)
lam=Y/X
Xp=expand(lam**2+a*lam-c-X); Yp=expand(-(lam+a)*Xp-b)
u=U(X); v=V(X); w=W(X,Y); al=b*Y/X-(d+1)
k=(u**2-A)/w
bp=-b**2*Xp
print('B0:',red(2*w**2-(D*u-B)*w+(u**2-A)*v))
print('B1:',red((u**2-A)*bp - w*W(Xp,Yp)))
print('B2a:',red(k-(D+2*al)))
print('B2b:',red(u+U(Xp)+al*k))
print('also v\'=2beta\':',red(V(Xp)-2*bp))
