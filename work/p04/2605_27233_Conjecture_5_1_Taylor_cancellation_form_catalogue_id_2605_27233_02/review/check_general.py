import sympy as sp
x,u,v=sp.symbols('x u v')
for d in [3,4,5]:
    e=sp.expand(sp.series(((1/x+u)**d+v)**sp.Rational(1,d),x,0,2*d+1).removeO())
    for n in range(d-1,2*d):
        c=sp.factor(e.coeff(x,n)); print(d,n,c)
    c=e.coeff(x,2*d-1); pred=sp.Rational(1,d)*sp.binomial(1-d,d)*v*u**d+sp.binomial(sp.Rational(1,d),2)*v**2
    print("d",d,"n=2d-1 matches:",sp.expand(c-pred)==0)
