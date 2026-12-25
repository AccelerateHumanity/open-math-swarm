from sympy import *
t,a,b,p,q,u,v,y=symbols('t a b p q u v y')
def I(xs):
    s=0
    for k in xs:
        l=1
        for i in xs:
            if i!=k: l*=(t-i)/(k-i)
        s+=integrate(expand(l**2),(t,-1,1))
    return factor(together(s))
f3=I([-1,a,1]); print('n3',f3, factor(f3-Rational(8,5)))
f=I([-1,a,b,1]); N,Dn=fraction(f); print('n4',f)
ga=factor(numer(together(diff(f,a)))); gb=factor(numer(together(diff(f,b))))
print(ga,'|',gb)
# remove factors nonvanishing on the open region
def core(g):
    c,fs=factor_list(g); r=1
    for h,m in fs:
        if h in (a-b,b-a,a-1,a+1,b-1,b+1): continue
        r*=h
    return expand(r)
A,B=core(ga),core(gb)
R=factor_list(resultant(A,B,a)); print('res b:'); 
for h,m in R[1]:
    print(m,degree(h,b),h if degree(h,b)<12 else '...',[N_.evalf(12) for N_ in Poly(h,b).real_roots() if abs(N_)<=1],flush=True)
w=symbols('w')
# minimal polys
f4=I([-1,-a,a,1]).subs(a,sqrt(u)); 
print('M4',factor_list(resultant(21*u**3+9*u**2+3*u-1,numer(together(f4-y)),u)))
f5=I([-1,-a,0,a,1]).subs(a,sqrt(u)); P5=3*u**4+33*u**3-39*u**2+25*u-6
print('M5',factor_list(P5),factor_list(resultant(P5,numer(together(f5-y)),u)),flush=True)
