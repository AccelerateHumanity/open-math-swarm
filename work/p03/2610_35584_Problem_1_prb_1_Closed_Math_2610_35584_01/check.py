"""Sanity checks (not part of the proof).
(1) Constant in the contraction step, affine psi, d=1,2.
(2) Main dyadic estimate in d=1:  Sum_I |f_I|^p |I|^{1-sp} w_I  <= C * dyadic seminorm^p of f=psi'
    for random multiscale f, psi passing near 0, on grids 2^-L."""
import numpy as np
rng=np.random.default_rng(1)
def contraction(d,p,sig,n,trials):
    delta=min(1-sig*p,(1-sig)*p); worst=0
    N=2**n; sub=8 if d==1 else 4
    pts=(np.arange(N*sub)+.5)/(N*sub)-.5
    for _ in range(trials):
        b=rng.normal(size=d)+1j*rng.normal(size=d)*rng.choice([0,1e-3,1]); nb=np.sqrt((abs(b)**2).sum())
        c=nb*(rng.normal()+1j*rng.normal()*rng.choice([0,1]))*10**rng.uniform(-3,1.5)
        if d==1: A=abs(c+b[0]*pts); al=A.reshape(N,sub).mean(1)
        else:
            A=abs(c+b[0]*pts[:,None]+b[1]*pts[None,:]); al=A.reshape(N,sub,N,sub).mean((1,3))
        wI=np.minimum(1,nb/N/np.maximum(al,1e-300))**p; wJ=min(1,nb/A.mean())**p
        lhs=wI.mean()*N**(sig*p)
        worst=max(worst,lhs/((n+1)*2.0**(-n*delta)*wJ))
    return worst
print("contraction: sum/( (n+1)2^{-n delta} w_J ), should stay bounded in n")
for d in (1,2):
    for p,s in ((1,.5),(1,.9),(1.3,.7),(2,.4),(5,.18)):
        print(d,p,s,[round(contraction(d,p,s,n,150),2) for n in (1,2,4,6 if d==2 else 9)])
def ratio(L,p,sig,kind):
    N=2**L; f=np.ones(1,complex)*(rng.normal()+1j*rng.normal())
    for k in range(L):
        a=(rng.normal(size=f.size)+1j*rng.normal(size=f.size)*rng.choice([0,1]))
        if kind=="sparse": a*=(rng.random(f.size)<min(1,4/f.size))*2.0**(k*sig)
        else: a*=2.0**(-k*.1)
        f=np.stack([f+a,f-a],1).ravel()
    if kind=="line": f=np.ones(N,complex)
    psi=np.cumsum(f)/N; psi=psi-psi[rng.integers(N)]+10.0**rng.uniform(-6,0)*rng.normal()*1j
    X=O=0
    for k in range(L+1):
        F=f.reshape(2**k,-1); m=F.mean(1); A=abs(psi).reshape(2**k,-1).mean(1); h=2.0**-k
        w=np.minimum(1,h*abs(m)/np.maximum(A,1e-300))**p
        X+=(abs(m)**p*w).sum()*h**(1-sig*p); O+=(abs(F-m[:,None])**p).mean(1).sum()*h**(1-sig*p)
    return X/(O+abs(f.mean())**p)
print("main estimate: max of X/(osc sum + top term)")
for p,s in ((1,.3),(1,.8),(2,.4),(5,.16),(1.3,.85)):
    print("sigma p=%.2f"%(p*s),p,s,{k:[round(max(ratio(L,p,s,k) for _ in range(150)),2) for L in (6,9,12)] for k in ("sparse","rough","line")})
