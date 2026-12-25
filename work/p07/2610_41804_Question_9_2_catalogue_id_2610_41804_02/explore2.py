import numpy as np
from math import pi,gamma
from scipy.integrate import cumulative_trapezoid as ct
from scipy.optimize import minimize
from explore1 import Sob,lam
t=np.linspace(1e-5,40,400001)
def kb(b):
    p=3/(b+2);k=0
    for th in np.linspace(0,.98,25):
        for e in np.linspace(.01,1.6,160):
            v=(lam*np.abs((1+th)/2/lam-e)**p+(1-lam)*((1-th)/2/(1-lam)+e)**p).min()
            k=max(k,((1-v**(1/p))/e-th)/(1-th*th))
    return k
def lbh(b,k):
    p=3/(b+2);ps=3*p/(3-p);A=np.cosh(t/2)**(-2*b)*np.exp(-2*b*k*np.tanh(t/2))
    m=A**ps*np.sinh(t);M=2*pi*(ct(m,t,initial=0)+t[0]**2/2)
    W=2*pi*np.sinh(t)*A**(1+ps*(1-1/p))
    r=(W/M**(2/3))[10:]
    return (2*pi)**(1/3)*r.min()*Sob(p)/Sob(1)
# upper: psi=f(t) rho^c, f=(cosh t)^-k mixture, quadrature in hyperbolic polar coords
def grid(n=300,m=128):
    x,w=np.polynomial.legendre.leggauss(n);T=14*(x+1)/2;w=w*7
    ph=(np.arange(m)+.5)*pi/m
    T,P=np.meshgrid(T,ph,indexing='ij')
    # rho = 1/(cosh t - sinh t cos ph)
    D=np.cosh(T)-np.sinh(T)*np.cos(P)
    lr=-np.log(D); lt=-(np.sinh(T)-np.cosh(T)*np.cos(P))/D; lp=-np.sin(P)/D  # d log rho/dt ; (1/sinh) d/dphi
    return T,lr,lt,lp,(w[:,None]*np.sinh(T)*2*pi/m)
T,lr,lt,lp,wt=grid()
def ub(ph,x0=None):
    b=3/ph-2;ps=3*ph/(3-ph)
    def q(v):
        k,a,g,c=v; ch=np.cosh(T);th=np.tanh(T)
        # phi=psi rho^b ; psi = rho^{-b} phi
        f=ch**-k*(1+a*th**2+g*th**4); L=-k*th+(2*a*th+4*g*th**3)/ch**2/(1+a*th**2+g*th**4)
        phi=np.abs(f)*np.exp(c*lr)
        E=np.sum(wt*(phi*np.sqrt((L+(c-b)*lt)**2+((c-b)*lp)**2))**ph)
        return (2*pi)**(1/3)*E**(1/ph)/np.sum(wt*phi**ps)**(1/ps)
    s=minimize(q,[1.8,0,0,0] if x0 is None else x0,method='Nelder-Mead',options=dict(maxiter=3000,xatol=1e-6,fatol=1e-9));return s.fun,s.x
if __name__=='__main__':
  x=None
  for b in (0,.02,.05,.1,.15,.2,.25,.3,.35,.4,.5,.6,.7,.8,.9):
    p=3/(b+2);k=kb(b) if b else 0
    u,x=ub(3/(2-b),x); 
    print('b',b,'p',round(p,4),'k',round(k,4),'LBhat',round(lbh(b,k),4),'LB k=0',round(lbh(b,0),4),'UB s(p^)',round(u,5),'slopeUB',(np.log(u/5.0239)/b if b else ''),x.round(3),flush=True)
