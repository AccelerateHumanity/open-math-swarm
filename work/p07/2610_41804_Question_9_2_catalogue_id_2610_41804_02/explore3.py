import numpy as np
from math import pi
from explore1 import Sob
from explore2 import ub
x,w=np.polynomial.legendre.leggauss(400);th=(x+1)*pi/4;w=w*pi/4  # rho=r+(1-r) sin^2 th
def K(g,r):
    e=2-1.5*g; rho=r+(1-r)*np.sin(th)**2; J=(1-r)*2*np.sin(th)*np.cos(th)
    if abs(e)<1e-9:
        A=(1+r**(1-g))/(-np.log(r)); lam=A; S=rho**(g-1)*(A*np.log(rho)+1)
    else:
        A=(1+r**(1-g))/(1-r**e); lam=A*e; S=rho**(g-1)*(A*rho**e+1-A)
    if S.min()<-1-1e-9: return np.nan,np.nan
    return lam,2*np.sum(w*J*rho**(1-g)*np.sqrt(np.maximum(0,1-S*S)))
rs=np.concatenate([10.**np.linspace(-9,-2,60),np.linspace(.011,.995,300)])
def Cg(g):
    v=[3*k**(1/3)*(l/2)**(2/3) for l,k in (K(g,r) for r in rs)]; i=int(np.nanargmin(v)); return v[i],(rs[i],rs[int(np.argmax(~np.isnan(v)))])

if __name__=="__main__":
  x0=None
  for b in (0,.05,.1,.15,.2,.25,.3,.35,.4,.45,.5,.6,.7,.8,.9,.95,1):
    p=3/(b+2);ps=3*p/(3-p);g=2*ps/3
    c,r=Cg(g); u,x0=ub(3/(2-b),x0) if b<1 else (0,x0)
    print(b,'g',round(g,3),'C',round(c,4),'r',r,'LB',round((2*pi)**(1/3)*c*Sob(p)/Sob(1),4),'UB',round(u,4),flush=True)
