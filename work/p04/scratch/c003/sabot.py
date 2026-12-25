# first order in 1/eps (weak disorder, eps->inf, a_i ~ eps) of I_A - I_{r,S}, per site x; units: M = a + i s, s=1/sqrt2 (eps=1)
import numpy as np
from scipy.special import gamma
from scipy.integrate import quad
from scipy.optimize import brentq
def b(p,r):
    f=lambda y:np.exp(-r*y*y)*2*y**-2*((1+y*y)**p-1)
    return np.sqrt(r)/(2*np.sqrt(np.pi))*(quad(f,0,1)[0]+quad(f,1,np.inf,limit=200)[0])
ap=lambda p:p-gamma(p+.5)/np.sqrt(np.pi)/gamma(p)
rs={p:brentq(lambda r:b(p,r)-ap(p),1e-7,5,xtol=1e-13) for p in(.05,.1,.25,.4,.5)}
print(rs)
def A(p,g,h):   # per-site first-order term / eta^(p+1)
    eta=np.sqrt(2)*abs(g.imag)
    # v=tan-like map; symmetrize v,-v
    F=lambda v:(np.sqrt(2)*abs((g-v*h*h/(1+v*g)).imag)/eta)**p-1
    f=lambda t:(lambda v:(F(v)+F(-v))/(np.sqrt(2)*np.pi*v*v)*np.exp(t))(np.exp(t)) if False else (F(np.exp(t))+F(-np.exp(t)))/(np.sqrt(2)*np.pi)*np.exp(-t)
    pk=np.log(1/abs(g)); I=quad(f,-14+pk,30+pk,points=[pk-3,pk-1,pk-.2,pk,pk+.2,pk+1,pk+3],limit=800,epsabs=1e-11)[0]
    return I/eta - p*(h*h).real/eta/eta*1.0
def S(p,g,h,r):
    eta=np.sqrt(2)*abs(g.imag); k=abs(h)**2/eta**2
    return 0 if k<1e-12 else 2*k*(b(p,r/2/k)-p/2)
s=1/np.sqrt(2)
for p in(.25,.5):
    g=1/(0+1j*s); print('1pt a=0',p,A(p,g,g),S(p,g,g,rs[p]),ap(p)-p/2)
    for a in(.3,1,3): 
        g=1/(a+1j*s); print(a,A(p,g,g)-S(p,g,g,rs[p]))
if __name__=='__main__':
    res=[]
    for p in(.1,.25,.5):
        for m1,m2 in((1,1),(1,2),(1,3),(1,5),(1,10),(1,30)):   # K_n: eigenvalue a1 mult m1, a2 mult m2
            n=m1+m2; best=(9,)
            for a1 in np.linspace(-4,4,33):
                for a2 in np.linspace(0,4,17):
                    g1,g2=1/(a1+1j*s),1/(a2+1j*s)
                    g=(g1+m2*g2)/n; h=(g1-g2)/n
                    A0=A(p,g,g)-S(p,g,g,rs[p]); Ax=A(p,g,h)-S(p,g,h,rs[p]) if abs(h)>1e-9 else 0
                    best=min(best,(A0+(n-1)*Ax,a1,a2,A0,Ax))
            print(p,'K',n,best,flush=True)
