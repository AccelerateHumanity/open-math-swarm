from sympy import cyclotomic_poly as C, Poly, symbols, primerange
x=symbols('x')
A=lambda p,q,r:Poly(C(p,x)**2*C(q,x)**2*C(p*q,x)**2*C(p*r,x)**2*C(q*r,x)*C(p*q*r,x),x)
B=lambda p,q,r:Poly(C(r,x)**2*C(q*r,x)*C(p*q*r,x),x)
a,b=A(2,3,7),B(2,3,7); print(a.all_coeffs(),b.all_coeffs(),a.eval(1),b.eval(1)); 
P=1
for d in (2,3,6,7,14,21,42): P*=C(d,x)
print((a*b-Poly(P**2,x)).is_zero)
