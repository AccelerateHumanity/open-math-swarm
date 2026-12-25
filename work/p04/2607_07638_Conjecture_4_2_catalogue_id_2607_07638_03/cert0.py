# find certificate at fixed rational n: w(k)=poly(k)/(k^a (k-1)^b)
import sympy as sp
k=sp.symbols('k')
def rec(n):
    return [-n**4*(21*n**2-77*n+71),3*(189*n**6-1071*n**5+2361*n**4-2640*n**3+1656*n**2-560*n+80),-3*(3*n-4)*(63*n**5-399*n**4+1039*n**3-1380*n**2+920*n-240),729*(n-2)**4*(21*n**2-35*n+15)]
def attempt(m,a,b,d):
    # m = n+3
    p=rec(sp.Integer(m))
    T=p[0]+p[1]*sp.Rational(1,m**3)*(m-k)**3+p[2]*sp.Rational(1,(m*(m-1))**3)*((m-k)*(m-1-k))**3+p[3]*sp.Rational(1,(m*(m-1)*(m-2))**3)*((m-k)*(m-1-k)*(m-2-k))**3
    c=sp.symbols('c0:%d'%(d+1))
    w=lambda t: sum(ci*t**i for i,ci in enumerate(c))/(t**a*(t-1)**b)
    e=(m-k)**3*(w(k+1)*(7*k**2+7*k+2)+8*(m-1-k)**3*w(k+2)/(k+1))-k**5*w(k)-T
    num=sp.numer(sp.together(e))
    eqs=sp.Poly(sp.expand(num),k).coeffs()
    return sp.solve(eqs,c,dict=True)
for a in range(0,6):
  for b in range(0,2):
    s=attempt(17,a,b,6+a+b)
    print(a,b,s)
