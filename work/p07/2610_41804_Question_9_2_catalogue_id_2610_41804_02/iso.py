# crude numerics: weighted isoperimetric constant C_g = inf int rho^{1-g} ds/(int rho^{1-3g/2})^{2/3}
import numpy as np
from scipy.optimize import minimize
from math import gamma,pi
N=400
th=(np.arange(N)+.5)*2*pi/N
def Q(c,g):
    r=np.exp(sum(ck*np.cos(k*th) for k,ck in enumerate(c[1:],1))) ; r=r*np.exp(c[0])
    f=np.fft.rfftfreq(N,1/N); 
    dr=np.fft.irfft(1j*f*np.exp(0j)*np.fft.rfft(r),N)
    R=1+r*np.cos(th)
    if R.min()<=1e-4: return 1e3
    z=r*np.sin(th)
    L=np.sum(R**(1-g)*np.sqrt(r*r+dr*dr))*2*pi/N
    dz=dr*np.sin(th)+r*np.cos(th)
    e=2-1.5*g
    F=np.log(R) if abs(e)<1e-12 else R**e/e
    V=np.sum(F*dz)*2*pi/N
    return L/V**(2/3)
def Sob(p,n=3):
    if p==1: return 3*(4*pi/3)**(1/3)
    K=pi**-.5*n**(-1/p)*((p-1)/(n-p))**(1-1/p)*(gamma(1+n/2)*gamma(n)/(gamma(n/p)*gamma(1+n-n/p)))**(1/n)
    return 1/K
def C(g):
    best=1e9
    for r0 in (.3,.5,.7,.85):
        x=np.zeros(9);x[0]=np.log(r0)
        s=minimize(Q,x,args=(g,),method='Nelder-Mead',options=dict(maxiter=20000,maxfev=20000,xatol=1e-9,fatol=1e-11,adaptive=True))
        s=minimize(Q,s.x,args=(g,),method='BFGS')
        if s.fun<best: best=s.fun;xb=s.x
    return best,xb
def up(p):  # trial fields a=rho/(1+a r^2+z^2)^k etc: psi=rho^c/(1+rho^2+z^2)^k
    ps=3*p/(3-p)
    u=np.linspace(-9,9,500);h=u[1]-u[0]
    # coordinates rho=e^x cosh.. use polar rho=e^u sin t, z=e^u cos t
    tt=(np.arange(400)+.5)*pi/2/400;U,T=np.meshgrid(u,tt)
    rr=np.exp(U);rho=rr*np.sin(T);z=rr*np.cos(T);J=rr*rr*h*(pi/2/400)*2
    def q(v):
        c,k,a=v[0],v[1],np.exp(v[2]);D=1+a*rho**2+z*z
        psi=rho**c/D**k
        pr=psi*(c/rho-2*k*a*rho/D);pz=-psi*2*k*z/D
        return (2*pi)**(1/3)*np.sum((pr**2+pz**2)**(p/2)*rho**(1-p)*J)**(1/p)/np.sum(psi**ps*rho**(1-ps)*J)**(1/ps)
    s=minimize(q,[2,1.5,0.],method='Nelder-Mead');return s.fun
for p in (1.0001,1.05,1.1,1.15,1.2,1.25,1.3,1.35,1.4,1.45,1.5):
    ps=3*p/(3-p);g=2*ps/3;ph=3*p/(4*p-3)
    c,x=C(g)
    print(p,round(ph,3),'gamma',round(g,3),'C',c,'lower s(p)',(2*pi)**(1/3)*c*Sob(p)/Sob(1),'upper s(p)',up(p) if p>1.01 else '', 'upper s(ph)',up(ph) if ph<2.9 else '',flush=True)
