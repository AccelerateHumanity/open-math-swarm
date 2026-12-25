"""Checks for Theorems 4-6 of the writeup.
(A) window limit of Theorem 6: xi = (1-g^2)+g^2 E - g r*zeta, zeta' = -zeta+g xi; does zeta reach 0 with xi<0?
(B) full switching run for m=2 from the initial data (one mode, lambda_i=1).
(C) |r(u,l)-r(u+tau,l)| is decreasing in l for al<=1/2, and tP'(t)<=al.
"""
import numpy as np
from math import sin,cos,pi,gamma,log,exp
# grid in log p, refined around 0: for alpha near 1 the density has a peak of width ~pi(1-alpha) there
lg=np.concatenate([np.linspace(-92,-6,1200)[:-1],np.linspace(-6,6,6001)[:-1],np.linspace(6,58,800)]); p=np.exp(lg); dl=np.gradient(lg)
def spec(al,lam=1.):
    # E_al(-lam t^al)=sum K e^{-pt}, P'=lam r = sum K p e^{-pt}
    return lam*sin(pi*al)/pi*p**al/(p**(2*al)+2*lam*p**al*cos(pi*al)+lam**2)*dl
def window(al,g,T=60.,h=.005):
    K=spec(al); n=int(T/h); E=np.array([(K*np.exp(-p*h*k)).sum() for k in range(n+1)]); E[0]=1
    W=E[:-1]-E[1:]; z=np.zeros(n+1); z[0]=g; x=1.
    for k in range(1,n+1):
        zm=.5*(z[:k]+np.append(z[1:k],z[k-1]))      # midpoint values, last one lagged
        x1=(1-g*g)+g*g*E[k]-g*(W[:k][::-1]*zm).sum()
        z[k]=z[k-1]*exp(-h)+(1-exp(-h))*g*(x+x1)/2; x=x1
        if z[k]<=0: return k*h,x
    return None
for al in (.3,.5,.9,.95,.99): print("quadrature: sum K =",al,spec(al).sum())
print("(A) alpha, 1-g -> time and xi when zeta=0 (None: not reached)")
for al in (.99,.95,.9,.8,.7,.6,.5,.4,.3):
    print(al,[ (d,window(al,1-d)) for d in (1e-4,1e-2,.03)])
def full(al,g,star,s1,cycles=3,h=.01):
    K=spec(al); E=lambda t:(K*np.exp(-p*t)).sum()
    zz=np.zeros_like(p); t=0.; x,y=(1.,0.) if star=='lt1' else (0.,1.); x0=x; mu=al if x0 else 1+al
    def step(h,a,e):
        nonlocal zz,t,x,y
        q=p*h; ph1=np.where(q>1e-6,-np.expm1(-q)/np.maximum(q,1e-300),1-q/2)
        ph2=np.where(q>1e-4,(1-ph1)/np.maximum(q,1e-300),.5-q/6)
        base=zz*np.exp(-q)+h*(ph1-ph2)*a*y; c=(K*p*h*ph2).sum(); k=x0*E(t+h)+(K*p*base).sum()
        th=.5 if h<.5 else 1.
        y1=(y*(1-h*(1-th))+h*e*((1-th)*x+th*k))/(1+h*th-h*e*c*a*th)
        zz=base+h*ph2*a*y1; x=k+c*a*y1; y=y1; t+=h
    s=s1
    for n in range(cycles):
        t0=t
        while t<s-1e-9: step(min(h+.02*(t-t0),s-t),g,g)
        X=x*t**mu; sg=np.sign(x); print(f"  t={t:.3g}: t^mu x={X:.5g}, y/x={y/x:.5g} (limit {g})",end='; '); t0=t
        while sg*y>0 and t<t0+50 and (t<t0+8 or sg*x<0): step(h/2,-g,g)
        if sg*y>0 and sg*x>=0 or t>=t0+50: print("no zero of y with x<0 (phase II fails)"); return
        print(f"y=0 after {t-t0:.3f}, x/X={x*t**mu/X:.4g}",end='; ')
        if sg*x>=0: print("FAILED"); return
        y=0.; t0=t
        while sg*x<0: step(h*(1+.02*(t-t0)),0,0)
        print(f"x=y=0 at t={t:.8g}"); s=100*t
print("(B) full runs")
for al,g in ((.95,.998),(.99,.98),(.9,.995)):   # the last pair is a negative control: window (A) gives no zero there
    for star in ('lt1','eq1'): print(al,g,star, "predicted phase-I limit %.5g"%(1/gamma(1-al)/(1-g*g)) if star=='lt1' else ''); full(al,g,star,1e6)
print("(C)")
bad=0;mx=0
for al in (.1,.3,.5):
    for tau in (1e-3,.1,1,30.):
        for u in (1e-4,.01,.3,2,50.):
            v=[]
            for lam in (1.,1.5,3,10,100):
                k=spec(al,lam)/lam*p; v.append((k*(np.exp(-p*u)-np.exp(-p*(u+tau)))).sum())
            bad+= any(v[i+1]>v[i]*(1+1e-9) for i in range(4)) or min(v)<0
    for t in np.logspace(-20,20,200): mx=max(mx,(spec(al)*p*t*np.exp(-p*t)).sum()/al)
print("violations",bad,"max tP'/al =",mx)
