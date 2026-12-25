"""Numerical check of the switching example (Theorem 4) and of the limits in Theorem 1(d).
One spatial mode, all lambda_i = 1, w = y by symmetry:
   D^alpha(x-x0) + x = a(t) y ,   y' = -y + b(t) y + e(t) x
|a|<=1, |b|<=B=1-eta, |e|<=delta=(1-eps)eta, so B+delta<1 is exactly (S).
x is computed from the spectral representation r(t)=int K(p) p exp(-pt) dp."""
import numpy as np, sys

from math import gamma, pi, sin, cos
def run(al, x0, y0, eta, eps, L, s1, cycles, h=0.02):
    lg=np.linspace(np.log(1e-40),np.log(1e25),3000); p=np.exp(lg)
    K=sin(pi*al)/pi*p**al/(p**(2*al)+2*p**al*cos(pi*al)+1)*(lg[1]-lg[0])  # K dp, dp = p dlog p
    E=lambda t:(K*np.exp(-p*t)).sum()
    print("quadrature check, sum K = 1:",K.sum())
    z=np.zeros_like(p); t=0.; x=x0; y=y0; f=0.; B=1-eta; de=(1-eps)*eta
    mu=al if x0 else 1+al
    def step(h,a,b,e):
        nonlocal z,t,x,y,f
        q=p*h; em=np.exp(-q); ph1=np.where(q>1e-6,-np.expm1(-q)/np.maximum(q,1e-300),1-q/2)
        ph2=np.where(q>1e-4,(1-ph1)/np.maximum(q,1e-300),.5-q/6)  # int (linear hat) for new value
        f0=a*y; base=z*em+h*(ph1-ph2)*f0
        c=(K*p*h*ph2).sum(); k=x0*E(t+h)+(K*p*base).sum()
        # x1 = k + c a y1 ; y: trapezoid rule
        g=b-1
        th=.5 if -g*h<.5 else 1.   # trapezoid rule, backward Euler for long steps
        y1=(y*(1+h*g*(1-th))+h*e*((1-th)*x+th*k))/(1-h*g*th-h*e*c*a*th)
        x1=k+c*a*y1; z=base+h*ph2*a*y1; t+=h; x,y=x1,y1
    s=s1
    for n in range(cycles):
        t0=t
        while t<s-1e-9: step(min(h+.02*(t-t0),s-t),1,B,de)
        X=x*t**mu
        print(f"cycle {n}: phase I ends t={t:.4g}  t^mu x={X:.5g}  y/x={y/x:.5g} (limit {1-eps:.5g})")
        sg=np.sign(x); t0=t
        while t<t0+L-1e-9: step(min(h+.02*(t-t0),t0+L-t),-1,B,0)
        print(f"   phase II ends: x/X={x*t**mu/X:.5g}, y/X={y*t**mu/X:.5g}")
        t0=t
        while sg*y>0 and sg*x<0: step(h/4,0,0,de)
        print(f"   phase III stops after {t-t0:.3f}: x/X={x*t**mu/X:.4g}, y/X={y*t**mu/X:.4g}")
        if sg*x>=0: print("   FAILED: x changed sign first"); return
        y=0.; t0=t
        while sg*x<0: step(h*(1+.02*(t-t0)),0,0,0)
        print(f"   phase IV: x=0,y=0 at t={t:.6g}")
        s=t*100
    if x0:
        print("predicted t^mu x limit, phase I:",x0/gamma(1-al)/eps)
al=float(sys.argv[1]); T=float(sys.argv[2]); star=sys.argv[3]
lg=np.linspace(np.log(1e-40),np.log(1e25),6000);p=np.exp(lg)
K=sin(pi*al)/pi*p**al/(p**(2*al)+2*p**al*cos(pi*al)+1)*(lg[1]-lg[0])
E=lambda t:(K*np.exp(-p*t)).sum()
ss=np.linspace(0,T,2001); v=np.array([np.exp(u)*E(u) for u in ss]); I=(v[1:]+v[:-1]).sum()/2*(ss[1]-ss[0])
eta=16/I; L=1.
while E(L)>E(T)/8: L*=1.05
eps=E(T)/8
print(f"alpha={al} T={T} eta={eta:.4g} L={L:.4g} eps={eps:.4g} exp(-eta L)={np.exp(-eta*L):.4f} (need >=0.75)  rho-cond B+delta={1-eta*eps:.8f}")
s1=float(sys.argv[4]) if len(sys.argv)>4 else 1e6; cyc=int(sys.argv[5]) if len(sys.argv)>5 else 3
if star=='eq1': print("autonomous prediction for t^(1+al) x:",al/gamma(1-al)/(eta*eps)/eps)
run(al,1. if star=='lt1' else 0.,0. if star=='lt1' else 1.,eta,eps,L,s1,cyc)
