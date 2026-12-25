"""Numerical check of the energy sign used in the write-up (radial quadrature, no PDE is solved).
zeta(y) = exp(4 - 1/((r-1)(2-r))) on 1<r<2.  For several (N,m,sigma,p>p_c) and small eps, and for
several candidate values L of the threshold, choose R as in the proof and check directly
(1) E(eps*zeta(2x/R)) < 0, (2) that bump <= u0, (3) sup u0 <= eps."""
import numpy as np
from math import pi, gamma
def trap(f,x): return float(np.sum((f[1:]+f[:-1])*np.diff(x))/2)
def zeta(r):
    o=np.zeros_like(r); i=(r>1)&(r<2); s=r[i]; o[i]=np.exp(4-1/((s-1)*(2-s))); return o
def energy(M,lam,N,m,s,p,n=200001):
    r=np.linspace(lam,2*lam,n); v=M*zeta(r/lam); w=N*pi**(N/2)/gamma(N/2+1)
    g=np.gradient(v**m,r)
    return .5*w*trap(g**2*r**(N-1),r)-m/(m+p)*w*trap(v**(m+p)*r**(s+N-1),r)
for N,m,s,p in [(3,2.,-1.,5.),(3,1.5,-.5,6.),(5,3.,-1.5,3.9),(11,1.2,-1.,2.)]:
    pc=m*(s+N)/(N-2); assert p>pc
    a=(s+2)/(p-m); w=N*pi**(N/2)/gamma(N/2+1)
    r=np.linspace(1,2,200001); z=zeta(r)
    I1=w*trap(np.gradient(z**m,r)**2*r**(N-1),r); I2=w*trap(z**(m+p)*r**(s+N-1),r)
    M0=((m+p)*I1/(2*m*I2))**(1/(p-m))
    # formula (2.29)
    e=energy(.7,3.,N,m,s,p); f=.5*.7**(2*m)*3.**(N-2)*I1-m/(m+p)*.7**(m+p)*3.**(N+s)*I2
    assert abs(e-f)<1e-6*abs(f)
    A=(a*m*(N-2-a*m))**(1/(p-m))
    for eps in (1.,.1,.01):
        for L in (A,2**a*M0):
            R=1.01*max(1,(L/eps)**(1/a),2*(M0/eps)**((p-m)/(s+2)))
            assert energy(eps,R/2,N,m,s,p)<0
            x=np.linspace(0,4*R,400001)
            u=np.where(x<R,eps,L*np.maximum(x,R)**(-a))
            assert np.all(eps*zeta(2*x/R)<=u*(1+1e-12)) and u.max()<=eps*(1+1e-12)
    print("ok",(N,m,s,p),"p_c=%.3f A=%.4f 2^a M0=%.3f"%(pc,A,2**a*M0))
