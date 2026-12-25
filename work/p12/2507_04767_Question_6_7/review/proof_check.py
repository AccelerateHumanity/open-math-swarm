# Independent check of the proof steps. Uses atomic tangent-angle measures (polygons, incl. a
# many-sided approximation of a half-disc with irregular angles) so averages are exact finite sums.
import numpy as np, sympy as sp
# 1. symbolic identities
a,b,s,t,c=sp.symbols('a b s t c',real=True)
idn=sp.sin(s-a)*sp.sin(t-b)-sp.sin(t-a)*sp.sin(s-b)+sp.sin(b-a)*sp.sin(s-t)
print("sine identity:", sp.simplify(sp.expand_trig(idn)))
x,r=sp.symbols('x r',real=True)
E=sp.Rational(1,2)+x/(2*sp.pi)+sp.atan(r*sp.sin(x)/(1-r*sp.cos(x)))/sp.pi
print("E' - Poisson:", sp.simplify(sp.diff(E,x)-(1-r**2)/(2*sp.pi*(1-2*r*sp.cos(x)+r**2))))
# 2. L1 norm against the Fourier series (4/pi) sum_{k odd} (1-r^k)/k^2
def En(r,x): return .5+x/(2*np.pi)+np.arctan2(r*np.sin(x),1-r*np.cos(x))/np.pi
def dEn(r,x): return (1-r*r)/(2*np.pi*(1-2*r*np.cos(x)+r*r))
def L1(f,n=2000000):
    x=(np.arange(n)+.5)*2*np.pi/n; return abs(f(x)).mean()*2*np.pi
k=np.arange(1,4000001,2.)
for rr in (0,.5,.9,.99,.999):
    print("a(%g): quad %.7f series %.7f"%(rr,L1(lambda x:En(rr,x)-1),4/np.pi*((1-rr**k)/k**2).sum()))
# 3. curves
rng=np.random.default_rng(1)
def poly(P):
    d=np.roll(P,-1)-P; L=abs(d); return np.unwrap(np.angle(d)),L/L.sum()
shapes={"square":poly(np.array([0,1,1+1j,1j])),"sliver":poly(np.array([0,1,.5+.002j])),
 "half-disc":poly(np.exp(1j*np.sort(np.r_[0,np.pi,rng.uniform(0,np.pi,300)]))),
 "random":poly((lambda u:u.real*3+1j*u.imag)(np.exp(1j*np.sort(rng.uniform(0,2*np.pi,9)))))}
def S(r,ph,th,w): return sum(wi*En(r,ph-ti) for ti,wi in zip(th,w))
N=400; 
def setup(r,th,w,phi):
    return S(r,phi,th,w)
for name,(th,w) in shapes.items():
    assert np.all(np.diff(th)>0) and th[-1]-th[0]<2*np.pi
    clos=abs((w*np.exp(1j*th)).sum())
    phi=th[0]-2*np.pi+np.linspace(0,6*np.pi,600001); h=phi[1]-phi[0]
    q=np.linspace(0,1,4001)
    cum=np.r_[0,np.cumsum(w)]; V=np.r_[0,np.cumsum(w*np.exp(1j*th))]
    C=np.interp(q,cum,V.real)+1j*np.interp(q,cum,V.imag)
    def curve(Sv):    # p(phi)=int e dS, by parts-exact Stieltjes trapezoid; gamma=p(theta(q))-p(theta(0))
        p=np.r_[0,np.cumsum(np.diff(Sv)*np.exp(1j*(phi[1:]+phi[:-1])/2))]
        tq=np.interp(q,Sv,phi); pq=np.interp(tq,phi,p.real)+1j*np.interp(tq,phi,p.imag)
        return pq-pq[0],tq
    errs=[]
    for rr in (.9,.99,.999,.9999):
        g,_=curve(setup(rr,th,w,phi)); errs.append(abs(g-C).max())
    r0,r1=.8,.97
    S0,S1=setup(r0,th,w,phi),setup(r1,th,w,phi); D=S1-S0
    W=np.r_[0,np.cumsum(-1j*np.exp(1j*(phi[1:]+phi[:-1])/2)*(D[1:]+D[:-1])/2*h)]
    length=0; dev=0; M=10; dt=1e-3
    for t0 in (np.arange(M)+.5)/M:
        gp,_=curve(S0+(t0+dt)*D); gm,_=curve(S0+(t0-dt)*D); g,tq=curve(S0+t0*D)
        num=(gp-gm)/(2*dt)
        Wq=np.interp(tq,phi,W.real)+1j*np.interp(tq,phi,W.imag); f=Wq-Wq[0]
        dev=max(dev,abs(num-f).max()); length+=abs(num).max()/M
    i=(phi>=phi[0]+2*np.pi)&(phi<phi[0]+4*np.pi)
    print("%-9s close %.0e  C0 err r=.9,.99,.999,.9999: %s | dGamma-W formula %.1e | length %.5f <= |S1-S0|_1 %.5f <= |E1-E0|_1 %.5f"%(name,clos," ".join("%.4f"%e for e in errs),dev,length,abs(D[i]).sum()*h,L1(lambda x:En(r1,x)-En(r0,x))))
