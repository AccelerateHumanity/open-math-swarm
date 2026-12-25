"""Independent sanity checks of the constants used in solution.lean (not a proof).
1. point_cmp: random and extreme admissible data.
2. phase_lip / phase_pt: random data.
3. d=1 Hardy inequality  int |f|^p (|f|/|u|)^T <= C A,  A = int int_0^inf |f(x+s)-f(x)|^p s^(-1-T),
   f=u', on smooth compactly supported complex u; ratio is recorded (only boundedness is claimed).
"""
import numpy as np
rng=np.random.default_rng(1)
def disc(n,extreme):
    r=np.where(rng.random(n)<extreme,1.0,np.sqrt(rng.random(n)))
    return r*np.exp(2j*np.pi*rng.random(n))
n=2_000_000
w1=w2=0.0
for p in (1,1.5,2,4):
  for T in (.05,.5,.95):
    M=12*np.exp(rng.random(n)*3); M[:n//2]=12
    rho=np.exp(rng.normal(size=n)); f0=np.exp(rng.normal(size=n))*np.exp(2j*np.pi*rng.random(n))
    delta=rho*rng.random(n); delta[::3]=rho[::3]
    a=abs(f0)
    al=rng.random(n)<.5     # half the samples use aligned (worst case) phases
    def ph():
        z=disc(n,.7); s=np.where(rng.random(n)<.5,1,-1)
        return np.where(al,abs(z)*s*f0/a,z)
    s=M*rho*(1+rng.random(n))/2; s[::5]=(M*rho/2)[::5]*(1+1e-12); s[1::5]=(M*rho)[1::5]
    u0=rho*a*ph(); f1=f0+a/(4*M)*ph(); u1=u0+s*f0+rho*a/2*ph()
    r=np.maximum(abs(u1)/abs(f1),delta)
    w1=max(w1,(abs(s-r)*M/(12*r)).max())
    L=a**p*rho**(-T)/(M*rho); R=2**p*3*M**T*abs(f1)**p*r**(-T)/r
    w2=max(w2,(L/R).max())
print("point_cmp: worst lhs/rhs",w1,w2,"(must be <=1)")
w3=w4=0
for d in (1,2,3,5):
    m=400000
    z=rng.normal(size=m)+1j*rng.normal(size=m); z*=np.exp(rng.normal(size=m)*2)
    a=np.exp(2*rng.normal(size=(m,d))); D=np.exp(2*rng.normal(size=m)); H=np.exp(2*rng.normal(size=m))
    u1=z+H*(a.sum(1)+D)*disc(m,.7)
    N=abs(np.conj(u1)/abs(u1)-np.conj(z)/abs(z))
    w3=max(w3,(N/(2*abs(u1-z)/abs(z))).max())
    mf=np.minimum(1,H[:,None]*a/abs(z)[:,None])
    w4=max(w4,(a.max(1)*N/(2*D+2*d*(a*mf).sum(1))).max())
print("phase_lip, phase_pt: worst lhs/rhs",w3,w4)
def ratio(p,T,u,f,X=12.,N=2**14):
    h=X/N; x=(np.arange(N)+.5)*h-X/2
    U=u(x);F=f(x)
    lhs=h*np.sum(np.where(abs(F)>0,abs(F)**(p+T)/np.maximum(abs(U),1e-300)**T,0))
    # log grid in s
    s=np.exp(np.linspace(np.log(1e-5),np.log(X),500)); ds=np.log(s[1]/s[0])
    A=0
    for t in s: A+=h*np.sum(abs(f(x+t)-F)**p)*t**(-T)*ds
    # x to the left of the window, and s beyond X
    for t in s:
        k=x[x-t<-X/2]; A+=h*np.sum(abs(f(k))**p)*t**(-T)*ds
    A+=2*h*np.sum(abs(F)**p)*X**(-T)/T
    return lhs/A
g=lambda x:np.exp(-x*x)
for p,T in ((1,.3),(1,.8),(2,.5),(2,.9),(4,.5),(4,.9)):
    best=0
    for k in range(40):
        c=rng.normal(size=5)+1j*rng.normal(size=5)*(k%2); c*=(3.0**(k%4))**-np.arange(5)
        P=np.polynomial.Polynomial(c); Q=P.deriv()-2*np.polynomial.Polynomial([0,1])*P
        best=max(best,ratio(p,T,lambda x:P(x)*g(x),lambda x:Q(x)*g(x)))
    M=max(12,(576*2**p)**(1/(1-T))); C=8*(4*M)**p*M**T
    print(f"Hardy p={p} T={T}: largest ratio {best:.3g}; constant from the proof {C:.3g}")
