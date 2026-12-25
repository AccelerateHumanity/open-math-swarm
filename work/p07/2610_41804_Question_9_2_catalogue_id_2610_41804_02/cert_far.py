"""b in [1/4,1): s(p) >= (2pi)^{1/3} C(g)/omega * Sob_p  versus trial f=cosh^-k for s(phat).  g=2/(1+b)."""
import sys
import cert_near as c
from cert_near import *
from cert_mid import trial_ints, tw
from multiprocessing import Pool
def NR(gb,r):   # floating point: critical lambda (guess only, verified below)
    import numpy as np
    g=float(gb); e=2-1.5*g; x=np.geomspace(max(r,1e-9),1,1500)[:-1]
    E=(x**e-1)/e if abs(e)>1e-9 else np.log(x)
    return float(((1+x**(1-g))/(-E)).min())   # S>=-1  <=> lam*|E|<=1+rho^{1-g}
def Eabs(x,gg): # int_x^1 u^{1-3g/2} du ; increasing in g, decreasing in x
    e=2-3*gg/2
    return -x.log() if e==0 else (1-x**e)/e
def Srange(a,b,Eh,El,g0,g1,lam):   # enclosure of S=rho^{g-1}(1-lam|E|) on [a,b]x[g0,g1]
    T0=1-lam*Eh; T1=1-lam*El; w0=a**(g1-1); w1=b**(g0-1)
    return T0*(w1 if T0<0 else w0), T1*(w1 if T1>0 else w0)
def Klow(g0,g1,lam,xs):
    """lower bound of 2*int_{xs[0]}^1 rho^{1-g} sqrt(1-S^2) drho (cells where |S|<1 is not certain count 0)"""
    tot=arb(0); Eh=Eabs(xs[0],g1)
    for a,b in zip(xs,xs[1:]):
        lo,hi=Srange(a,b,Eh,Eabs(b,g0),g0,g1,lam); Eh=Eabs(b,g1)
        m=arb(max(abs(lo).upper(),abs(hi).upper()))
        if m<1: tot+=2*(b-a)*b**(1-g0)*(1-m*m).sqrt()
    return arb(tot.lower())
def check(g0,g1,lam,lo):
    """certify S>=-1 on [lo,1] by adaptive bisection (log scale)"""
    st=[(arb(lo),arb(1),0)]
    while st:
        a,b,d=st.pop()
        if Srange(a,b,Eabs(a,g1),Eabs(b,g0),g0,g1,lam)[0]>-1: continue
        if d>24: return False
        m=arb((a*b).sqrt().mid()); st+=[(a,m,d+1),(m,b,d+1)]
    return True
def zero_end(g0,g1,lam,x0):
    """certify S>=-1 on (0,x0]: |E|<=1/e if e>0; |E|<=rho^{-eta}/(e+eta) if eta>0, e+eta>0"""
    e1=2-3*g1/2
    if e1>0 and lam/e1-1<1: return True
    if g0>1:
        for t in (.05,.2,.5,.7,.9):
            eta=t*(g0-1)
            if e1+eta>0 and lam*x0**(g0-1-eta)/(e1+eta)<1: return True
    return False
def grid(r,n):
    """nodes r+(1-r)sin^2, merged with a geometric grid"""
    import math
    A={r+(1-r)*math.sin(math.pi/2*i/n)**2 for i in range(n+1)}|{r**(i/n) for i in range(n+1)}
    return [arb(r)]+[arb(x) for x in sorted(A) if r<x<1]+[arb(1)]
def Cbound(args):
    """certify C(g)>=need for all g in [g0,g1]; returns (True, smallest ratio bound/need)"""
    g0,g1,need=args; need=arb(need); f0=float(g0.p)/float(g0.q); f1=float(g1.p)/float(g1.q); g0,g1=arb(g0),arb(g1)
    B=lambda lam,K: 3*K**(arb(1)/3)*(lam/2)**(arb(2)/3)
    v=(arb(7)/10)**(g1-arb(2)/3)*(80*arb.pi()/3)**(arb(1)/3)      # (i) r>=7/10
    if not v>need: return False,'end'
    worst=float((v/need).lower())
    L=lambda r: min(NR(f0,r),NR(f1,r),NR((f0+f1)/2,r))
    lam=None                                                     # (ii) 0<r<=rlo, one lambda
    for fac in (.99,.98,.97,.95,.92,.9,.85):
        l=arb(fac*L(1e-12)); x0=arb(2)**-200
        if check(g0,g1,l,x0) and zero_end(g0,g1,l,x0): lam=l;break
    if lam is None: return False,'lambda'
    for rlo in (.05,.04,.03,.02,.01,.005,.002,.001,.0003):
        v=B(lam,Klow(g0,g1,lam,grid(rlo,300)))
        if v>need: break
    else: return False,'small r %f'%float((v/need).mid())
    worst=min(worst,float((v/need).lower())); ra=rlo
    while ra<.7:                                                 # (iii) r in [ra,rb]
        for q in (1.3,1.15,1.08,1.04,1.02):
            rb=min(ra*q,.7); v=None
            for fac in (.99,.98,.97,.95,.92):
                l=arb(fac*L(ra))
                if check(g0,g1,l,ra):
                    v=B(l,Klow(g0,g1,l,grid(rb,300))); break
            if v is not None and v>need: break
        else: return False,'r=%g'%ra
        worst=min(worst,float((v/need).lower())); ra=rb
    return True,worst
def soblow(b0,b1):   # lower bound of Sob_p on b-cell, p=3/(2+b), 1/p=(2+b)/3
    a=hull(arb(2+b0)/3,arb(2+b1)/3); p=1/a; X=1-a   # 1-1/p=(1-b)/3 >=0
    G=((3*a).gamma()*(4-3*a).gamma()/((arb(5)/2).gamma()*2))**(arb(1)/3)
    lead=arb.pi().sqrt()*3**a.lower()
    if b1<Q(9,10): f=((3-p)/(p-1))**X
    else: f=arb(1)     # (3-p)/(p-1)>=1 and exponent >=0
    return (lead*f*G).lower()
def D_exact(k,q): # 4 pi^2 int f^q mean(rho^{3-q}) sinh = |psi/rho|_q^q for psi=(2rho/(1+|x|^2))^k
    al=((k-1)*q+3)/2; be=((k+1)*q-3)/2; c1=((k-1)*q+2)/2
    B=lambda u,v: u.gamma()*v.gamma()/(u+v).gamma()
    return 2*arb.pi()*2**(k*q)*B(al,be)/2*B(c1,arb(1)/2)
def job(args):
    b0,b1,k=args; k=arb(k); h=Q(1,40)
    P=[3/(2-b0),3/(2-b1)]; r=trial_ints(k,0,0,[('E',p,3-2*p) for p in P])
    N1=[(tw+u.log())/arb(p) for u,p in zip(r,P)]
    N2=lambda b: D_exact(k,3/(1-arb(b))).log()*(1-arb(b))/3
    n0=N2(b0); sl=(n0-N2(b0-h))/arb(h)
    up=max(((N1[0]-n0).upper()),((N1[1]-n0-sl*arb(b1-b0)).upper()))   # affine majorant on cell
    ub=arb(up).exp().upper()
    need=(ub*(36*arb.pi())**(arb(1)/3)/((2*arb.pi())**(arb(1)/3)*soblow(b0,b1))).upper()
    g0,g1=2/(1+b1),2/(1+b0)
    res=Cbound((g0,g1,need))
    return b0,b1,float(ub),float(need),res
if __name__=='__main__':
    ks=lambda b: '%.2f'%(1.95+1.9*b+1.1*b*b) 
    J=[]; b=Q(1,4)   # cell ends avoid b=1/2 (g=4/3), where the exponent 2-3g/2 vanishes
    while b<1:
        fb=float(b.p)/float(b.q); b1=b+(Q(1,200) if fb<.4 or b in (Q(49,100),Q(101,200)) else Q(1,100)); J.append((b,b1,ks(fb))); b=b1
    ok=True
    with Pool(3) as P:
        for r in P.imap(job,J):
            ok&=r[4][0]; print(*r,flush=True)
    print('ALL',ok)
