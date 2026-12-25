import numpy as np
from math import pi,log
from explore1 import Sob
from explore2 import lbh
from explore3 import Cg
from scipy.integrate import solve_ivp
from scipy.optimize import minimize_scalar,minimize
S=5.02395  # refined below
# psi_* in r variable
def shoot(a,R=1e6):
    f=lambda x,y:[-(y[1]/np.exp(x))**2*np.exp(x), np.exp(2*x)*(1+2*np.exp(x))**-1.5*y[0]**2]
    ev=lambda x,y:y[0]; ev.terminal=True
    return solve_ivp(f,[-14,np.log(R)],[a,a*a*np.exp(-28)/2],rtol=1e-12,atol=1e-14,events=ev,dense_output=True)
lo,hi=2.18,2.20
for _ in range(60):
    m=(lo+hi)/2;s=shoot(m)
    if s.t_events[0].size: hi=m
    else:
        r=np.exp(s.t[-1]);v,J=s.y[:,-1]
        if v<J*J/r: hi=m
        else: lo=m
s=shoot(lo);print('a*',lo)
x,w=np.polynomial.legendre.leggauss(400)
T=6.5*(x+1);w=w*6.5; r=(np.exp(2*T)-1)/2; v,J=s.sol(np.log(r)); v1=(J/np.sinh(T))**2
bad=T>5; J0=s.sol(np.log((np.exp(10)-1)/2))[1]
v=np.where(bad,J0**2/r,v);v1=np.where(bad,(J0/np.sinh(T))**2,v1)
m=400;ph=(np.arange(m)+.5)*pi/m
def avg(s_): return np.mean((np.cosh(T)[:,None]-np.sinh(T)[:,None]*np.cos(ph)[None])**(-s_),axis=1)
dV=2*pi*np.sinh(T)*w
def N1(p,f1): return log(np.sum(dV*f1**p*avg(3-2*p)))/p
def N2(p,f): q=3*p/(3-p); return log(np.sum(dV*f**q*avg(3-q)))/q
L=log(2*pi)/3
S=np.exp(L+N1(1.5,v1)-N2(1.5,v));print('S',S)
for b in (1e-4,.05,.1,.15,.2,.25,.3):
    p=3/(2-b);print('psi* trial',b,(L+N1(p,v1)-N2(p,v)-log(S))/b, 'N1 chord',(N1(p,v1)-N1(1.5,v1))/b,'N2',-(N2(p,v)-N2(1.5,v))/b)
for k in (1/7,2/15,.1,.05):
    print('k',k,[(b1,round(log(lbh(b1,k)/S)/b1,4)) for b1 in (.25,.3,.35,.4,.45,.5,.55,.6)])
C=np.cosh(T);TT=np.tanh(T)
for b in (.15,.2,.25,.3,.4,.5,.6,.7,.8,.9,.95,1-1e-3):
    p=3/(2-b);q=lambda k:np.exp(L+N1(p,k*C**-k*TT)-N2(p,C**-k))
    z=minimize_scalar(q,bounds=(1.05,6),method='bounded'); pp=3/(2+b);ps=3*pp/(3-pp);c,_=Cg(2*ps/3)
    print(b,'UB sech^k',round(z.fun,4),round(z.x,3),'k=2:',round(q(2),4),'LB_C',round((2*pi)**(1/3)*c*Sob(pp)/Sob(1),4))
