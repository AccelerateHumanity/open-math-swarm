import sympy as sp
k,n=sp.symbols('k n')
# m=n+3 ; T scaled by ((n+1)(n+2)(n+3))^3
exec(open('cert0.py').read().split('def attempt')[0])
def rec2(m):
    return [c.subs(sp.Symbol('t'),m) for c in map(sp.sympify,rec(sp.Symbol('t')))]
p=rec2(n+3); m=n+3
T=p[0]*(m*(m-1)*(m-2))**3+p[1]*((m-1)*(m-2))**3*(m-k)**3+p[2]*(m-2)**3*((m-k)*(m-1-k))**3+p[3]*((m-k)*(m-1-k)*(m-2-k))**3
c=sp.symbols('c0:6')
w=lambda t: sum(ci*t**i for i,ci in enumerate(c))
e=sp.expand((k+1)*((m-k)**3*w(k+1)*(7*k**2+7*k+2)-k**5*w(k)-T)+8*(m-k)**3*(m-1-k)**3*w(k+2))
eqs=sp.Poly(e,k).coeffs()
s=sp.solve(eqs,c,dict=True)[0]
W=sp.factor(sum(s[ci]*k**i for i,ci in enumerate(c)))
print("w =",W)
for ci in c: print(sp.factor(s[ci]))
print(sp.expand(e.subs(s)))
# Franel: (n+2)^2F(n+2)-(7n^2+21n+16)F(n+1)-8(n+1)^2F(n); base C(n+2,j)^3; G=j^3 C^3 v(j)
j=k;m=n+2
T=(m**2*(m*(m-1))**3-(7*n**2+21*n+16)*(m-1)**3*(m-j)**3-8*(n+1)**2*((m-j)*(m-1-j))**3)
for d in range(1,7):
    c=sp.symbols('v0:%d'%(d+1)); v=lambda t: sum(ci*t**i for i,ci in enumerate(c))
    e=sp.expand((m-j)**3*v(j+1)-j**3*v(j)-T)
    s=sp.solve(sp.Poly(e,j).coeffs(),c,dict=True)
    if s: print("v =",sp.factor(v(j).subs(s[0]))); break
