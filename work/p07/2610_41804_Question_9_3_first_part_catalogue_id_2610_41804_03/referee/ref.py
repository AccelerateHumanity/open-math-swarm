"""Referee check, independent of check.py: ODE shooting in t for psi_* and for the eigenvalues of T;
symbolic check of identity (3.1); nonradial-in-start test of the rate from other initial profiles."""
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
# (3.1) symbolically, J'=rK psi^2, psi'=-J^2/r^2
r,c,J,p=sp.symbols('r c J p',positive=True); K=(1+2*r)**sp.Rational(-3,2)
d=lambda f: sp.diff(f,r)+sp.diff(f,J)*r*K*p**2+sp.diff(f,p)*(-J**2/r**2)
F=lambda f:-(r**2/(2*J))*d(f)
W=-J**2/r+c*p
print("identity (3.1) difference:",sp.simplify(d(F(W))-2*r*K*p*W-r*p**2*K*(r*sp.diff(K,r)/K-sp.Rational(3,2)*(c-1))))
t0=1e-4
def rhs(t,y): s=np.sinh(t); return [-(y[1]/s)**2,y[0]**2*s]
def shoot(a,T=14,**k): return solve_ivp(rhs,(t0,T),[a-a**4*t0**3/12*0-a**4*t0**2/8,a*a*t0**2/2],method='DOP853',rtol=1e-12,atol=1e-15,**k)
# fast decay <=> psi(T) = J^2 * int_T^inf 1/sinh^2 = J^2 (coth T -1)
def g(a,T=9.):
    y=shoot(a,T).y[:,-1]; return y[0]-y[1]**2*2/(np.exp(2*T)-1)
a=brentq(g,2.0,2.4,xtol=1e-14); print("psi(0)=",a)
def full(t,y,mu):
    s=np.sinh(t); P,J,I,e,j=y; return [-(J/s)**2,P*P*s,P**3*s,-2*J*j/s**2/mu,2*P*s*e]
def end(mu,T=9.,n=False):
    y0=[a-a**4*t0**2/8,a*a*t0**2/2,0,1-a**3*t0**2/(2*mu),a*t0**2]
    S=solve_ivp(full,(t0,T),y0,args=(mu,),method='DOP853',rtol=1e-12,atol=1e-15)
    P,J,I,e,j=S.y[:,-1]
    if n: return I,int(np.sum(np.diff(np.sign(S.y[3]))!=0))
    return e-2*J*j/mu*2/(np.exp(2*T)-1)
I,_=end(1.,n=True); print("S^T=",2*np.pi*I**.5)
ms=np.concatenate([np.linspace(.12,1.2,220),np.linspace(1.2,5,60)]); v=[end(m) for m in ms]
for i in range(len(ms)-1):
    if v[i]*v[i+1]<0:
        m=brentq(end,ms[i],ms[i+1],xtol=1e-12); print("eigenvalue",m,"zeros",end(m,n=True)[1])
print("end(1) (nonzero = nondegenerate):",end(1.))
# iteration on a log-type grid, trapezoid with 40000 points, three rough starts
t=np.linspace(1e-6,18,60001); h=t[1]-t[0]; s=np.sinh(t)
cum=lambda f: np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2)*h])
def R(f): x=cum(f*f*s); y=(x/s)**2; q=cum(y); return q[-1]-q+x[-1]**2*2/(np.exp(2*t[-1])-1),x
nr=lambda f:(cum(abs(f)**3*s)[-1])**(1/3)
def lim():
    f=1/np.cosh(t)**2
    for _ in range(80): f=R(f)[0]; f/=nr(f)
    return f
fs=lim(); Qodd=lambda f:2*np.pi*nr(f)**3/np.sqrt(cum(R(f)[1]**3/s**2)[-1]); Qs=Qodd(fs)
for name,f in [("indicator(1,2)",((t>1)&(t<2))*1.),("exp(-t)",np.exp(-t)),("spike t^-1/2 e^-2t",t**-.5*np.exp(-2*t)),("far bump",np.exp(-(t-6)**2))]:
    f=f/nr(f); E=[];G=[]
    for k in range(16): E.append(nr(f-fs)); G.append(Qodd(f)-Qs); f=R(f)[0]; f/=nr(f)
    print(name,"err ratios",[round(E[k+1]/E[k],4) for k in range(5,14,2)],"energy ratios",[round(G[k+1]/G[k],4) for k in range(5,11)])
