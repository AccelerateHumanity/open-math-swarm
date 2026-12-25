"""Floating-point sanity test of Lemma 3: E(phi) >= int (|phi*'|-b*Thetahat*phi*)_+^p dV for non-radial phi."""
import numpy as np
rng=np.random.default_rng(1); k=2/15
x=np.linspace(-7,7,1800); ds=x[1]-x[0]     # rho=e^x cos-type coords: rho=e^x sech y , z=e^x tanh y ; metric dy^2... use rho=e^u,z grid instead
u=np.linspace(-6,4,1600);z=np.linspace(-9,9,1600);U,Z=np.meshgrid(u,z,indexing='ij');R=np.exp(U);du=u[1]-u[0];dz=z[1]-z[0]
dV=du*dz/R
def dist(r0,z0): return np.arccosh(1+((R-r0)**2+(Z-z0)**2)/(2*R*r0))
for trial in range(8):
    b=rng.uniform(.05,.25);p=3/(2+b);n=rng.integers(1,4)
    phi=sum(rng.uniform(.5,2)*np.clip(1-(dist(np.exp(rng.uniform(-1,.8)),rng.uniform(-1.5,1.5))/rng.uniform(.6,2.0))**2,0,None)**2 for _ in range(n))
    fu,fz=np.gradient(phi,du,dz); E=np.sum(dV*((fu-b*phi)**2+(R*fz)**2)**(p/2))
    o=np.argsort(-phi.ravel()); M=np.cumsum(dV.ravel()[o]); f=phi.ravel()[o]
    t=np.linspace(.02,np.arccosh(1+M[f>0].max()/2/np.pi),400); fs=np.interp(2*np.pi*(np.cosh(t)-1),M,f)
    th=np.tanh(t/2); h=np.clip(-np.gradient(fs,t)-b*(th+k*(1-th*th))*fs,0,None)
    print(round(b,3),n,'E',round(E,4),'1D',round(np.trapezoid(h**p*2*np.pi*np.sinh(t),t),4))
