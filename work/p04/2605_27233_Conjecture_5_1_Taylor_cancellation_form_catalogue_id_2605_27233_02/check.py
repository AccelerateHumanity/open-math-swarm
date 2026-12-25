import sympy as sp
M,u,v,x=sp.symbols('M u v x')
d=3
# expansion of ((M+u)^3+v)^(1/3) in 1/M
e=((1/x+u)**3+v)**sp.Rational(1,3)
s=sp.series(e,x,0,7).removeO()
s=sp.expand(s)
B=lambda n:sum(sp.binomial(sp.Rational(1,d),m)*sp.binomial(1-d*m,r)*v**m*u**r for m in range(1,n+2) for r in range(0,n+1) if d*m-1+r==n)
for n in range(-1,7):
    c=s.coeff(x,n) if n!=0 else s.subs(x,0)
    pred = {-1:1,0:u}.get(n, B(n) if n>=1 else 0)
    print(n, sp.simplify(c-pred))
# the Lean-used expansion coefficients
pred= 1/x+u+ v/3*(x**2-2*u*x**3+3*u**2*x**4-4*u**3*x**5) - v**2/9*x**5
print('lean expansion ok:', sp.simplify(sp.expand(sp.series(e,x,0,6).removeO())-sp.expand(pred)))
# identity sum a u^3 = s1 sum a u^2 - s2 sum a u + s3 sum a
a=sp.symbols('a1:4'); U=sp.symbols('u1:4')
s1=sum(U); s2=U[0]*U[1]+U[0]*U[2]+U[1]*U[2]; s3=U[0]*U[1]*U[2]
S=lambda r: sum(a[i]*U[i]**r for i in range(3))
print('vieta:',sp.expand(S(3)-(s1*S(2)-s2*S(1)+s3*S(0))))
