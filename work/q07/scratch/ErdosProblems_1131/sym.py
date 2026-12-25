from sympy import *
t,a,b=symbols('t a b')
def I(xs):
    s=0
    for k in xs:
        l=1
        for i in xs:
            if i!=k: l*=(t-i)/(k-i)
        s+=integrate(expand(l**2),(t,-1,1))
    return factor(together(s))
print('n3 general a,0,-a',I([a,0,-a]))
f=I([1,a,-a,-1]);print('n4',f)
d=factor(numer(together(diff(f,a))));print(d);p=Poly(d,a)
print([r for r in p.nroots() if abs(im(r))<1e-12])
f=I([1,a,0,-a,-1]);print('n5',f)
d=factor(numer(together(diff(f,a))));print(d,[r for r in Poly(d,a).nroots() if abs(im(r))<1e-12],flush=True)
