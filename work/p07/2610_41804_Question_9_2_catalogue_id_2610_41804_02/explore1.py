import numpy as np
from math import pi,gamma
from scipy.integrate import cumulative_trapezoid as ct
def Sob(p,n=3):
    if p==1: return 3*(4*pi/3)**(1/3)
    K=pi**-.5*n**(-1/p)*((p-1)/(n-p))**(1-1/p)*(gamma(1+n/2)*gamma(n)/(gamma(n/p)*gamma(1+n-n/p)))**(1/n)
    return 1/K
t=np.linspace(1e-4,40,400001)
def lb1(b):
    p=3/(b+2);ps=3*p/(3-p);X=np.cosh(t/2);e=2*b*ps
    # M=2pi int 4 X^{-e+1} dX (sinh t dt = 4 X dX)
    M=2*pi*(4*np.log(X) if abs(e-2)<1e-12 else 4*(X**(2-e)-1)/(2-e))
    W=2*pi*np.sinh(t)*X**(-2*b*(1+ps*(1-1/p)))
    r=W/M**(2/3); i=r.argmin()
    return p,(2*pi)**(1/3)*r[i]*Sob(p)/Sob(1),t[i]
if __name__=="__main__":
  for b in np.arange(0,1.0001,.05): print(round(b,3),*[round(x,4) for x in lb1(b)])
lam=np.linspace(1e-4,1-1e-4,20001)
