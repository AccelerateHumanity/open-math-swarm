# S=I case. moments const,t,K,Q (as polynomial coeffs of x^1..x^4), delta
import sympy as S
x,n,a,s,T=S.symbols('x n a s tau')
th=(1+T)/n
def red(t2,tau,s_,a_,nn):
    pass
t,K,Q,D,One=S.symbols('t K Q D One')
pair=2*Q-4*T*(K-Q)+4*th*(t-K)-(n-2)*(T**2*Q-2*T*th*K+th**2*t)-T**2*D+2*T*th*t-th**2 \
 +(t-K)+T**2*(n-1)*K+th**2*(n-1)+2*T*(t-K)-2*th*(1-t)-2*T*th*(n-1)*t
ic=(n-1)*(n-2)*(n-3)/n**3
L=S.expand(ic-(1-6*t+D+8*K-6*Q)-pair)
cD=L.coeff(D,1)   # -(1)+tau^2
B=(1-s)*K+s*n*(Q-2*a*K+(2*a/n+a**2)*t-a**2/n)
L2=S.expand(L.subs(D,0)+cD*B)
p=S.expand(L2.subs({t:x**2,K:x**3,Q:x**4}))
c0=p.subs(x,0); p=S.expand(p-c0+c0*x)
q,r=S.div(S.Poly(p-(S.diff(p,x).subs(x,1/n))*(x-1/n),x),S.Poly((x-1/n)**2,x))
print('rem',S.simplify(r.as_expr()));print([S.factor(k) for k in q.all_coeffs()]); 
import numpy as np
from scipy.optimize import differential_evolution
f=S.lambdify((n,T,s,a,x),q.as_expr(),'numpy'); X=np.linspace(0,1,201)
for nn in [4,5,6,7,8,10,20]:
    g=lambda v:-np.min(f(nn,v[0],v[1],v[2],X))
    r=differential_evolution(g,[(-1,1),(0,1),(-3,3)],seed=1,tol=1e-10)
    print(nn,-r.fun,r.x)
