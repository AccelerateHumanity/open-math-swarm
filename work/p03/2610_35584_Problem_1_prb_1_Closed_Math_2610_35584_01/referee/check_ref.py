# independent checks: (a) Lemma, affine + small perturbation, complex slope, d=1,2,3 ; (b) d=1 seminorm ratio [G]^p/[f]^p
import numpy as np
rng=np.random.default_rng(5)
def lemma(d,t,p,n,M):
    N=2**n*M; g=(np.arange(N)+.5)/N-.5
    X=np.stack(np.meshgrid(*[g]*d,indexing='ij'))
    b=rng.normal(size=d)+1j*rng.normal(size=d)
    c=(rng.normal()+1j*rng.normal())*rng.choice([0,.1,.5,3,30])
    if rng.random()<.5:                      # vanishes on a hyperplane
        ph0=np.exp(1j*rng.random()); b=b.real*ph0; c=c.real*ph0
    b=b/np.linalg.norm(b)
    eps=2.**(-n*(d+1))/8; k=rng.integers(1,2**n+1,size=d)
    ph=2*np.pi*np.tensordot(k,X,1); a=eps/np.linalg.norm(2*np.pi*k)
    psi=c+np.tensordot(b,X,1)+a*np.sin(ph)
    f=b.reshape((d,)+(1,)*d)+a*np.cos(ph)*(2*np.pi*k).reshape((d,)+(1,)*d)
    def bl(A):
        return A.reshape([2**n,M]*d).mean(axis=tuple(range(1,2*d,2)))
    lam=2.**-n
    FI=np.sqrt(sum(abs(bl(f[i]))**2 for i in range(d))); AI=bl(abs(psi))
    w=np.minimum(1,lam*FI/AI)**p
    L=(lam**(d-t*p)*FI**p*w).sum()
    FJ=np.sqrt(sum(abs(f[i].mean())**2 for i in range(d))); wJ=min(1,FJ/abs(psi).mean())**p
    return L/((n+1)*2.**(-n*min(1-t*p,(1-t)*p))*FJ**p*wJ)
for d,ns,M in((1,(1,2,4,6,8,10),8),(2,(1,2,3,4,5,6),6),(3,(1,2,3,4),4)):
  for p,t in((1,.5),(1,.9),(2,.3),(2,.45),(5,.15),(1.3,.7)):
    print('lemma d',d,'p',p,'t',t,[round(float(max(lemma(d,t,p,n,M) for _ in range(60))),3) for n in ns],flush=True)
def semi(F,h,t,p):
    s=0.
    for j in range(1,len(F)): s+=2*(abs(F[j:]-F[:-j])**p).sum()*h*h/(j*h)**(1+t*p)
    return s
for p,t in((1,.5),(1,.8),(2,.3),(2,.45),(4,.2)):
  out=[]
  for N in(512,1024,2048,4096):
    best=0;h=1/N;x=(np.arange(N)+.5)*h
    r2=np.random.default_rng(1)
    for tr in range(12):
      K=2**(tr%6+1); al=.6+t; win=np.sin(np.pi*x)**2
      psi=sum((r2.normal()+1j*r2.normal()*(tr%3>0))*k**-al*np.sin(2*np.pi*k*x+6.3*r2.random()) for k in range(1,K+1))*win
      f=np.gradient(psi,h);A=abs(psi);P=np.where(A==0,1,psi/np.where(A==0,1,A))
      best=max(best,semi(np.conj(P)*f,h,t,p)/semi(f,h,t,p))
    out.append(round(float(best),3))
  print('semi^p p',p,'t',t,out,flush=True)
