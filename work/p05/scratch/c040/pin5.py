import sympy as sp
h,x2=sp.symbols('h x2')
y1=h/(5*x2); y2=h/(5*(1-x2)); x1=1-h/(5*(h-y2))
eqD=sp.together(x1*(h-y1)-h/5); 
F=sp.factor(sp.numer(eqD)); print(F)
eqE=sp.factor(sp.numer(sp.together((x2-x1)*(y2-y1)-h/5))); print(eqE)
