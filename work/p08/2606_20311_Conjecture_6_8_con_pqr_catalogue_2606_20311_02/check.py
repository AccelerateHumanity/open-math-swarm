# Independent check of the counterexample (a,b,c,d)=(2,2,1,1), (p,q,r)=(2,3,7)
from sympy import cyclotomic_poly, Poly, symbols, expand
x=symbols('x'); c=lambda n: cyclotomic_poly(n,x)
def AB(p,q,r,a,b,cc,d):
    A=x*c(p)**2*c(q)**2*c(p*q)**a*c(p*r)**b*c(q*r)**cc*c(p*q*r)**d
    B=x*c(r)**2*c(p*q)**(2-a)*c(p*r)**(2-b)*c(q*r)**(2-cc)*c(p*q*r)**(2-d)
    return Poly(expand(A),x), Poly(expand(B),x)
for args in [(2,3,7,2,2,1,1),(3,2,7,2,1,2,1)]:
    A,B=AB(*args)
    print(args, 'A min coeff', min(A.all_coeffs()), 'A(1)=',A.eval(1), 'deg',A.degree(),
          '| B min coeff', min(B.all_coeffs()), 'B(1)=',B.eval(1),'deg',B.degree())
    print(' A coeffs', A.all_coeffs()[::-1]); print(' B coeffs', B.all_coeffs()[::-1])
    full=Poly(x**2*sum(x**i for i in range(42))**2,x); print(' A*B == (x(1-x^42)/(1-x))^2:', A*B==full)
