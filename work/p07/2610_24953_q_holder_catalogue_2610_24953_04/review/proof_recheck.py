# Independent recheck (floating point, not a proof) of the Lipschitz counterexample.
# Primitive built by cumulative piecewise integration over [-L,L] (not the closed form of the author's
# script), cross-checked by quadrature. Extremal radii are found by grid + ternary refinement for
# f and for -f separately, and compared with {0} u {solutions of r cos(r-j phi)=sin(r-j phi)}.
import numpy as np
from math import pi, sin, cos, atan
ph=.1; ep=.01; L=pi+ph; P=2*L; s=100*sin(.09)
def red(x): return x-P*np.floor((x+L)/P)            # to [-L,L)
def f(x):
    z=red(x)
    return np.where(z>=0,np.maximum(-s*z,np.sin(z-ph)),np.minimum(-s*z,np.sin(z+ph)))
def G(x):                                             # int_{-L}^z f, three pieces
    z=red(x)
    p1=lambda z:cos(-L+ph)-np.cos(z+ph)               # z in [-L,-ep]: f=sin(z+ph)
    a=p1(-ep)
    p2=lambda z:a-s*(z*z-ep*ep)/2
    b=p2(ep)
    p3=lambda z:b+cos(ep-ph)-np.cos(z-ph)
    return np.where(z<=-ep,p1(z),np.where(z<=ep,p2(z),p3(z)))
# quadrature check of G
rng=np.random.default_rng(1)
err=0
for _ in range(200):
    a,b=np.sort(rng.uniform(-9,9,2)); n=200000; t=a+(np.arange(n)+.5)*(b-a)/n
    err=max(err,abs(f(t).mean()*(b-a)-(G(b)-G(a))))
print('s=%.6f G(L)-G(-L)=%.1e  max quadrature error %.1e'%(s,float(G(L-1e-15)-G(-L)),err))
def A(y,r): return (G(y+r)-G(y-r))/(2*r)
def root(c):
    lo,hi=0.,40.
    for _ in range(200):
        m=(lo+hi)/2
        if m-atan(m)<c: lo=m
        else: hi=m
    return lo
crit=sorted((root(j*ph+k*pi),j,k) for j in range(3) for k in range(0,4) if (j or k) and root(j*ph+k*pi)<P)
print('Crit',[(round(r,5),j,k) for r,j,k in crit]); C=np.array([c[0] for c in crit])
R=np.linspace(0,2.5*P,500001)[1:]                     # also beyond one period
def extremal(y,sg):
    v=sg*A(y,R); k=int(v.argmax()); best=v[k]
    if best<=sg*float(f(np.array(y)))+1e-9: return 0.
    lo,hi=R[max(k-1,0)],R[min(k+1,len(R)-1)]
    for _ in range(60):
        a=lo+(hi-lo)/3; b=hi-(hi-lo)/3
        if sg*A(y,a)<sg*A(y,b): lo=a
        else: hi=b
    return (lo+hi)/2
ys=np.concatenate([np.linspace(0,L,602)[1:-1],np.linspace(0,.15,151)[1:]+1e-5,np.linspace(pi-.03,L,141)[:-1]+1e-5,[ph,pi]])
for sg,name in((1,'max of A_r f'),(-1,'min of A_r f')):
    cnt={};worst=0
    for y in ys:
        r=extremal(y,sg)
        if r: d=abs(C-r).min(); worst=max(worst,d)
        cnt[round(r,3)]=cnt.get(round(r,3),0)+1
    print(name,'centres in (0,L):',sorted(cnt.items()),'max distance to Crit %.1e'%worst)
# Arc radii: smallest gap to the extremum, divided by min(y,L-y).  Claim: >0 for max;
# for min, >0 or A_0 is at least as small.
gM=gm=9.
for y in ys:
    v=A(y,R); fy=float(f(np.array(y))); M=max(v.max(),fy); m=min(v.min(),fy); w=min(y,L-y)
    for c in (y,P-y):
        r=np.linspace(max(c-ep,1e-9),c+ep,401); a=A(y,r)
        gM=min(gM,(M-a).min()/w)
        bad=a<fy-1e-12
        if bad.any(): gm=min(gm,(a[bad]-m).min()/w)
# The second figure is spoiled by cancellation at r=1e-9 (A_r=A_0 exactly there); see proof_recheck_arc.py.
print('arc radii: min scaled gap to max %.4f; to min (where A_r<A_0) %.4f'%(gM,gm))
# pointwise inequalities used
z=np.linspace(-ep,P-ep,2000001); print('min f-sin(z-ph) on [-ep,P-ep]: %.1e'%(f(z)-np.sin(z-ph)).min())
z=np.linspace(-.01,.03,400001); print('min f+s z on [-.01,.03]: %.1e'%(f(z)+s*z).min())
z=np.linspace(-.23,.23,400001); print('max|f| on |z|<=.23: %.4f'%abs(f(z)).max())
