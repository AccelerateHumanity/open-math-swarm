# separable f=g(x1)+g(x2): sup of F-ratio over all admissible data; p=g'', r=p^-1/2 is 1-Lipschitz
import numpy as np
rng=np.random.default_rng(0)
def ratio(z):
    r1,r2,s1,s2,ex,mix,h1,h2,k=z
    D=abs(r2-r1)+ex
    # min int p: r goes up to M then down; max: down to m then up
    M=(D+r1+r2)/2; lo=1/r1+1/r2-2/M
    m=(r1+r2-D)/2
    hi=2/m-1/r1-1/r2 if m>1e-9 else 1e9
    I=lo+mix**2*(min(hi,1e6)-lo) if False else lo*(1-mix)+min(hi,1e4)*mix
    q=I/D; p1,p2=r1**-2,r2**-2
    d1,d2=-2*s1*r1**-3,-2*s2*r2**-3   # p'
    # x1<x2, x2-x1=D
    C=d1*h1**3+d2*h2**3
    dq=(p2*h2-p1*h1)/D-q*(h2-h1)/D
    N=p1*h1*h1+p2*h2*h2+2*q*k*k
    return abs(C+6*dq*k*k)/(2*N**1.5)
best=0
from scipy.optimize import minimize
def dec(y):
    y=np.array(y); y[:2]=1.5*np.tanh(y[:2]); y[4]=np.clip(y[4],-6,3); return (np.exp(y[0]),np.exp(y[1]),np.sin(y[2]),np.sin(y[3]),np.exp(y[4])+1e-6,(np.sin(y[5])**2)**2,y[6],y[7],y[8])
for it in range(400):
    y=rng.normal(size=9); y[4]-=2
    r=minimize(lambda y:-ratio(dec(y)),y,method='Nelder-Mead',options=dict(maxiter=6000,maxfev=6000,xatol=1e-9,fatol=1e-12,adaptive=True))
    if -r.fun>best+1e-9: best=-r.fun; print(it,best,dec(r.x),flush=True)
