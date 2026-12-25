"""Floating-point sanity checks (NOT part of the proof) for the write-up."""
import numpy as np
# nodes: Gauss-Legendre panels in t on (0,Tm); integrals by spectral cumulative quadrature
Tm=16.; NP=160; m=12
x,wg=np.polynomial.legendre.leggauss(m)
V=np.vander(x,m,increasing=True)
C=np.array([[(xi**(k+1)-(-1)**(k+1))/(k+1) for k in range(m)] for xi in x])@np.linalg.inv(V)
edges=Tm*(np.linspace(0,1,NP+1))**1.5
h=np.diff(edges)/2
t=(edges[:-1,None]+h[:,None]*(x+1)).ravel(); W=(h[:,None]*wg).ravel(); n=t.size
Cum=np.zeros((n,n))                      # int_0^t
for p in range(NP):
    s=slice(p*m,(p+1)*m); Cum[s,:p*m]=W[:p*m]; Cum[s,s]=h[p]*C
Tail=W[None,:]-Cum                       # int_t^Tm
sh=np.sinh(t)
J=lambda f:Cum@(f*f*sh)
def R(f):
    j=J(f); return Tail@(j*j/sh**2)+4*j[-1]**2*np.exp(-2*Tm)/2
I=lambda g:W@g
nrm=lambda f:I(abs(f)**3*sh)**(1/3)
f=1/np.cosh(t)**2
for _ in range(200): f=R(f); f/=nrm(f)
g=R(f); c=nrm(g)**(-1/3); psi=c*f          # R(c f)=c^4 R f = c f  <=> c^3 |Rf| =1
print("fixed point residual",abs(R(psi)-psi).max()," psi(0)~",psi[0]," I*",I(psi**3*sh), "2pi sqrt I*",2*np.pi*I(psi**3*sh)**.5)
Js=J(psi)
T=Tail@np.diag(2*Js/sh**2)@Cum@np.diag(2*psi*sh)
ev=np.sort(np.linalg.eigvals(T).real)[::-1]; print("eigs T",ev[:6]," sum squares",(ev**2).sum())
# identity L(r v'+c v)= r v^2 [ rK' - 3/2 (c-1) K ] tested weakly:  w - T w = T-type image of the source
r=(np.exp(2*t)-1)/2; K=(1+2*r)**-1.5; Kp=-3*(1+2*r)**-2.5
rvp=-Js**2/r
for cc in (-1.,0.,.5,1.):
    w=rvp+cc*psi
    # F[w]=int_0 (2rKvw + src) dr , w=int_t^inf 2J F/sinh^2 dt ; dr=(1+2r)dt
    src=r*psi**2*(r*Kp-1.5*(cc-1)*K)*(1+2*r)
    rhs=Tail@(2*Js/sh**2*(Cum@(2*psi*sh*w+src)))
    print("c",cc,"identity residual",abs(rhs-w).max())
# second variation  int J j^2/sinh^2 <= int psi h^2 sinh  on psi-perp
rng=np.random.default_rng(1); worst=0
for _ in range(2000):
    a=rng.normal(size=6); hh=sum(a[k]*t**k*np.exp(-rng.uniform(.8,3)*t) for k in range(6))
    hh=hh-psi*I(psi**2*hh*sh)/I(psi**3*sh); j=Cum@(2*psi*hh*sh)
    worst=max(worst,I(Js*j*j/sh**2)/I(psi*hh*hh*sh))
print("max ratio on psi-perp",worst,"(mu_2)")
# rates from A_T
fs=psi/nrm(psi); u=.75/np.cosh(t)**2; S=2*np.pi*I(psi**3*sh)**.5
odd=lambda f:J(f)/sh
mo=lambda f:I(J(f)**3/sh**2)
pe=po=pq=None
for k in range(16):
    v=u/nrm(u); e=nrm(v-fs)
    o=I(abs(J(v)/mo(v)**(1/3)-J(fs)/mo(fs)**(1/3))**3/sh**2)**(1/3)
    Ru=R(v); q=2*np.pi*mo(v)/nrm(Ru)**1.5-S   # Q(u_{2k+2})-S
    if pe: print(k,"even %.3e %.4f odd %.3e %.4f energy(per double) %.3e %.4f"%(e,e/pe,o,o/po,q,q/pq))
    pe,po,pq=e,o,q; u=Ru
