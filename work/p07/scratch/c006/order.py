import numpy as np
from scipy.optimize import minimize
# (1) traces and derivative of log s_T(p), s_T=S^{1/p}, at p=3/2
for N in (4000,16000):
    T=18; t=T*np.linspace(0,1,N+1)**2; sh=np.sinh(t); d=np.diff(t)
    cum=lambda y: np.concatenate([[0],np.cumsum((y[1:]+y[:-1])/2*d)])
    I=lambda y: cum(y*sh)[-1]
    p=1/np.cosh(t)**2; p/=I(p**3)**(1/3)
    for k in range(80):
        J=cum(p*p*sh); q=np.zeros_like(t); q[1:]=(J[1:]/sh[1:])**2
        c=cum(q); f=c[-1]-c+q[-1]/2; m=I(f**3); p=f/m**(1/3)
    p*=m**(-1/9); J=cum(p*p*sh); q[1:]=(J[1:]/sh[1:])**2
    L=-np.log((1+np.cosh(t))/2); I0=I(p**3)
    lq=np.log(np.where(q>0,q,1)); lp=np.log(p)
    A=I(q**1.5*(lq-2*L))/I0; B=I(p**3*(lp-L))/I0
    # trace of A and A^2: kernel G(max) 2 psi sinh, G=int_t^inf 2J/sinh^2
    g=np.zeros_like(t); g[1:]=2*J[1:]/sh[1:]**2; g[0]=g[1]; G=cum(g); G=G[-1]-G
    w=2*p*sh; trA=cum(G*w)[-1]; trA2=2*cum(G*G*w*cum(w))[-1]
    print(N,'psi(0)',p[0],'I',I0,I(q**1.5),'dlog s_T/dp',2/3*A-4/3*B,'tr',trA,'trA2',trA2)
# (2) trial families psi=rho^c/(1+r^2)^k for the toroidal constant
x=np.linspace(-14,14,701); th=(np.arange(200)+.5)/200*np.pi/2
X,TH=np.meshgrid(x,th,indexing='ij'); r=np.exp(X); rho=r*np.sin(TH); z=r*np.cos(TH)
W=2*2*np.pi*r*r*(x[1]-x[0])*(np.pi/2/200)
def s(par,p):
    c,k,e=par; ps=3*p/(3-p); h=1+rho**2+(1+e)*0+z**2
    if c<=0 or k<=0: return 1e9
    h=1+np.exp(e)*rho**2+z**2
    f=rho**c*h**-k
    fr=c*f/rho-2*k*np.exp(e)*rho*f/h; fz=-2*k*z*f/h
    N=(W*(fr**2+fz**2)**(p/2)*rho**(1-p)).sum(); D=(W*f**ps*rho**(1-ps)).sum()
    return N**(1/p)/D**(1/ps) if np.isfinite(N) and np.isfinite(D) else 1e9
for p in (1.05,1.1,1.2,1.3,1.4,1.5,1.6,1.7,1.8,2,2.2,2.4,2.6):
    ph=3*p/(4*p-3); v=[]
    for P in (p,ph):
        b=min((minimize(s,[2,k,0],args=(P,),method='Nelder-Mead',options=dict(maxiter=250)) for k in (1.6,2.2)),key=lambda o:o.fun); v.append((b.fun,b.x.round(2)))
    print(p,round(ph,3),'s_T~',v[0],'s_S~',v[1], 'T smaller' if v[0][0]<v[1][0] else 'S smaller')
