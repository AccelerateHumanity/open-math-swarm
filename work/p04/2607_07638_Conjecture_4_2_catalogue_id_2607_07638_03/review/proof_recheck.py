"""Independent recheck of the proof: exact symbolic identities, positivity, small cases, numerics."""
from math import comb, factorial as F
from sympy import symbols, Poly, expand, Rational as Q, Function
n,k,y,x,F0,F1=symbols('n k y x F0 F1')
P=lambda x:x**4*(21*x**2-77*x+71)
A=lambda x:3*(189*x**6-1071*x**5+2361*x**4-2640*x**3+1656*x**2-560*x+80)
B=lambda x:3*(3*x-4)*(63*x**5-399*x**4+1039*x**3-1380*x**2+920*x-240)
C=lambda x:729*(x-2)**4*(21*x**2-35*x+15)
l=lambda x:27*x**4-54*x**3+48*x**2-18*x
u=lambda x:l(x)+15
v=lambda n,k:4*k**3-18*k**2*n-30*k**2+27*k*n**2+93*k*n+78*k-14*n**3-74*n**2-128*n-72
w=lambda n,k:(567*k**4*n**2+2457*k**4*n+2673*k**4-3024*k**3*n**3-20286*k**3*n**2-45378*k**3*n-33858*k**3
 +6111*k**2*n**4+55860*k**2*n**3+190747*k**2*n**2+288560*k**2*n+163251*k**2-5544*k*n**5-64533*k*n**4
 -298506*k*n**3-686156*k*n**2-784003*k*n-356286*k+1911*n**6+27139*n**5+159320*n**4+494895*n**3+857931*n**2+786924*n+298296)
t=lambda n,k:(n+2)**2*((n+2)*(n+1))**3-(7*n**2+21*n+16)*(n+1)**3*(n+2-k)**3-8*(n+1)**2*((n+2-k)*(n+1-k))**3
T=lambda n,k:(-P(n+3)*((n+3)*(n+2)*(n+1))**3+A(n+3)*((n+2)*(n+1))**3*(n+3-k)**3
 -B(n+3)*(n+1)**3*((n+3-k)*(n+2-k))**3+C(n+3)*((n+3-k)*(n+2-k)*(n+1-k))**3)
z=lambda e:expand(e)==0
assert z(t(n,0)-(n+2)**3*(n+1)**2*v(n,1))
assert z((k+1)**3*(n+1)**2*v(n,k+1)+t(n,k+1)-(n+1-k)**3*(n+1)**2*v(n,k+2))
print('Franel certificate: base and step ok')
# (K+2)^2 f(K+2) replaced through the Franel recurrence
R2=(7*k**2+21*k+16)*F1+8*(k+1)**2*F0
assert z(T(n,0)-(n+3)**3*(n+1)**3*8*(n+2)**3*w(n,2))
assert z((k+1)**3*(n+1)**3*((k+1)**2*k*w(n,k+1)*F1+8*(n+2-k)**3*w(n,k+2)*F0)+T(n,k+1)*F1
  -(n+2-k)**3*(n+1)**3*((k+1)*w(n,k+2)*R2+8*(n+1-k)**3*w(n,k+3)*F1))
print('main certificate: base and step ok')
def pos(name,e):
    c=Poly(expand(e),y).all_coeffs(); assert all(a>0 for a in c),(name,c); print(name,'deg',len(c)-1,'all coefficients positive')
N=y+8; cu=C(N)*(N-2)**4-B(N)*l(N-2); cl=C(N)*(N-2)**4-B(N)*u(N-2)
pos('P',P(N));pos('C',C(N));pos('l(y+6)',l(y+6));pos('c',cu);pos("c'",cl)
pos('upper',u(N)*P(N)*l(N-1)*l(N-2)-N**4*(A(N)*l(N-1)*l(N-2)+cu*(N-1)**4))
pos('lower',N**4*(A(N)*u(N-1)*u(N-2)+cl*(N-1)**4)-l(N)*P(N)*u(N-1)*u(N-2))
X=y+6
pos('mono',l(X+1)*X**4-u(X)*(X+1)**4)
pos('logconcave',l(X+1)**2*X**4*(X+2)**4-u(X)*u(X+2)*(X+1)**8)
pos('27x^4-u',27*X**4-u(X)); pos('l-(27x^4-54x^3)',l(X)-27*X**4+54*X**3)
# sequence straight from the definition
def dfn(n):return sum((F(n)//(F(i)*F(j)*F(n-i-j)))**3 for i in range(n+1) for j in range(n+1-i))
M=400
f=[sum(comb(m,j)**3 for j in range(m+1)) for m in range(M+1)]
a=[sum(comb(m,j)**3*f[j] for j in range(m+1)) for m in range(M+1)]
assert a[:61]==[dfn(m) for m in range(61)]
print(a[:9])
assert all(P(m)*a[m]==A(m)*a[m-1]-B(m)*a[m-2]+C(m)*a[m-3] for m in range(3,M+1))
print('claim bounds fail at n =',[m for m in range(1,M+1) if not l(m)*a[m-1]<m**4*a[m]<u(m)*a[m-1]])
assert all(a[m+1]**2<a[m]*a[m+2] for m in range(M-1))           # ratio increasing
assert all(a[m+1]**3*a[m+3]<a[m+2]**3*a[m] for m in range(M-2))  # r(m)r(m+2)<r(m+1)^2
# root ratio decreasing, exact integers: a(m)^((m+1)(m+2)) a(m+2)^(m(m+1)) < a(m+1)^(2m(m+2))
assert all(a[m]**((m+1)*(m+2))*a[m+2]**(m*(m+1))<a[m+1]**(2*m*(m+2)) for m in range(1,41))
print('direct checks ok; r(399)=',a[400]/a[399])
