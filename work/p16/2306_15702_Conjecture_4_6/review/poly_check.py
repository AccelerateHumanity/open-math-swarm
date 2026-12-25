"""Reviewer: symbolic check of the algebra behind the last step and quadA/quadB."""
from sympy import *
a,b,m,g,h,t,q,c,x,z,s=symbols('a b m g h t q c x z s')
E=a*b*(1-m);DA=a*b**2*(g+1-2*m);DB=b*a**2*(h+1-2*m);n=a+b
PA=a*b*g*(9*a**2/16+a*b/4);PB=a*b*h*(9*b**2/16+a*b/4)
Q=n**4/8-(2*E**2+n**2*E-n*(DA+DB)+PA+PB)
T=n**4/8-2*(a*b)**2*(1-m)**2-n**2*a*b*m+a*b*g*(n*b-9*a**2/16-a*b/4)+a*b*h*(n*a-9*b**2/16-a*b/4)
print("Q identity",expand(Q-T)==0)
# case I with s=n^2, q=ab
R=s**2/8-2*q**2*(1-m)**2-s*q*m+q*m**2*(7*s/16+5*q/8)
print("case I subst",expand(T.subs({g:m**2,h:m**2})-R.subs({s:n**2,q:a*b}))==0)
P=Poly(expand(R.subs(s,1)),m);A2,A1,A0=P.all_coeffs()
print("case I disc",factor(4*A2*A0-A1**2-2*q*(1-4*q)*(Rational(7,32)-13*q/16+5*q**2/4)*1),discriminant(Rational(7,32)-13*q/16+5*q**2/4,q))
# case II
U=expand(T.subs({g:m,h:m**2}).subs(a,2*b+t));V=Poly(U,b,t)
for mon,co in V.terms(): print("case II",mon,co,"disc",discriminant(co,m) if co.has(m) else '-')
print("key",expand(36*c**3-b*(6*c-b)**2-4*c**3-(2*c-b)**2*(8*c-b)))
print("2c>=b:",expand(9*a**2*c**2-4*(a**2*b*c+a**2*b*(2*c-b))-a**2*(3*c-2*b)**2))
print("2c<b:",expand(4*c*(9*a**2*c**2-4*(4*b*c*x*(a-x)+x*a*b*(2*c-b)))-((8*c*x-a*(6*c-b))**2*b+a**2*(36*c**3-b*(6*c-b)**2))))
