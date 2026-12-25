from sympy import *
X,l,b=symbols('X l b')
# theta series
R=sqrt((1+3*X+X**2)*(1-X+X**2))
th=series((1+X+X**2+R)/2,X,0,7).removeO();ph=series((1+X+X**2-R)/2,X,0,8).removeO()
print(th,'|',ph)
x=expand(1+X-ph);y=expand(1+X-ph/X)
f=lambda z,e: exp(e*log(z))
Br=(f(th,l)*(1+X)+f(x,l) - f(th,l-1)*(x**2+X*y**2)-th*f(x,l-2))
print(factor(series(Br,X,0,5).removeO().expand()))
