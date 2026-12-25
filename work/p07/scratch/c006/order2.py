import numpy as np
from scipy.optimize import minimize
x=np.linspace(-10,10,301); th=(np.arange(100)+.5)/100*np.pi/2
X,TH=np.meshgrid(x,th,indexing='ij'); r=np.exp(X); rho=r*np.sin(TH); z=r*np.cos(TH)
W=2*2*np.pi*r*r*(x[1]-x[0])*(np.pi/2/100)
def s(par,p):
    c,k,e=par; ps=3*p/(3-p); h=1+rho**2+(1+e)*0+z**2
    if c<=2-2/p+0.25 or k<=0 or c>12 or k>40: return 1e9
    h=1+np.exp(e)*rho**2+z**2
    f=rho**c*h**-k
    fr=c*f/rho-2*k*np.exp(e)*rho*f/h; fz=-2*k*z*f/h
    N=(W*(fr**2+fz**2)**(p/2)*rho**(1-p)).sum(); D=(W*f**ps*rho**(1-ps)).sum()
    return N**(1/p)/D**(1/ps) if np.isfinite(N) and np.isfinite(D) else 1e9
for p in (1.05,1.1,1.2,1.3,1.4,1.5,1.6,1.7,1.8,2,2.2,2.4,2.6):
    ph=3*p/(4*p-3); v=[]
    for P in (p,ph):
        b=min((minimize(s,[2.2,k,0],args=(P,),method='Nelder-Mead',options=dict(maxiter=250)) for k in (1.6,2.2)),key=lambda o:o.fun); v.append((b.fun,b.x.round(2)))
    print(p,round(ph,3),'s_T~',v[0],'s_S~',v[1], 'T smaller' if v[0][0]<v[1][0] else 'S smaller')
