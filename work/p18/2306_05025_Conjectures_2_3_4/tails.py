from sympy import *
x,S=symbols('x S')
exec(open('check1.py').read().split('for (a,b,c,d)')[0])
a,b,c,d=2,5,4,9
A = a**2*b**2*(d+1)**2 - 2*a*b*(2*b**4+b**2*c*(d+1)-(d+1)**3) + b**4*(c**2-4*(2*d+1)) - 2*b**2*c*(d+1)**2 + (d+1)**4
B = 2*(a**2*b**2*(d+1) + a*b*(3*(d+1)**2-b**2*c) - 2*(b**4+b**2*c*(d+1)-(d+1)**3))
C = a**2*b**2 + 6*a*b*(d+1) - 2*(b**2*c-3*(d+1)**2)
D = 2*(a*b+2*(d+1))
F = -(a*b*(d+1)+2*b**4-b**2*c+(d+1)**2)
G = 2*(b**4-d-1)-a*b
R = A*x**4+B*x**3+C*x**2+D*x+1
pts=mult(a,b,c,d,10)
X=lambda n: pts[n+1][0]; Y=lambda n: pts[n+1][1]
def alpha(n): return 1 if n==0 else (-1 if n==1 else b*Y(n-1)/X(n-1)-(d+1))
def beta(n): return 1 if n==1 else -b*b*X(n-1)
# represent g_n = (p + q S)/r, S^2=R
def simp(p,q,r):
    # rationalize: (p+qS)/r ; normalize by gcd
    g=gcd(gcd(Poly(p,x),Poly(q,x)),Poly(r,x))
    p,q,r=[cancel(t/g.as_expr()) for t in (p,q,r)]
    return expand(p),expand(q),expand(r)
p,q,r = 2*b**4*x*(-(F*x**2+G*x-1)), 2*b**4*x, expand(R-(F*x**2+G*x-1)**2)
p,q,r=simp(p,q,r)
for n in range(6):
    print(n,'g_n = (',factor(p),') + (',q,')S over',factor(r))
    # 1/g_n = r/(p+qS) = r(p-qS)/(p^2-q^2R)
    den=expand(p*p-q*q*R)
    ip,iq,ir = r*p, -r*q, den
    # g_{n+1} = (1 - alpha x - 1/g_n)/(beta x^2)
    al=alpha(n); be=beta(n+1)
    # 1/g_{n+1} = beta x^2 /(1-al x - (ip+iq S)/ir) = beta x^2 ir / ((1-al x) ir - ip - iq S)
    P2=expand((1-al*x)*ir-ip); Q2=-iq
    # g_{n+1} = (P2 + Q2 S)/(beta x^2 ir)
    p,q,r=simp(P2,Q2,expand(be*x**2*ir))
