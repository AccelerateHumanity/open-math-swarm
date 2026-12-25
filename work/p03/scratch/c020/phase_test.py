# Adversarial test (d=1) of [conj(P) psi']_{sigma,p} <= C [psi']_{sigma,p}, P=psi/|psi|, sigma*p<1 vs >1
# Haar (dyadic Besov) seminorms; psi' = piecewise constant on [0,1] dyadic grid, psi(0)=c.
import numpy as np
rng=np.random.default_rng(1)
def sem(g,s,p):
    n=int(np.log2(len(g)));tot=0;a=g.copy()
    for k in range(n,0,-1):
        d=np.abs(a[0::2]-a[1::2]);a=(a[0::2]+a[1::2])/2
        tot+=2.0**(k*s*p-k)*np.sum(d**p)
    return (tot+abs(a[0])**p)**(1/p)
def ratio(g,c,s,p):
    h=1/len(g);psi=c+np.concatenate([[0],np.cumsum(g)])*h
    m=(psi[1:]+psi[:-1])/2
    P=np.where(np.abs(m)>1e-300,m/np.maximum(np.abs(m),1e-300),0)
    return sem(np.conj(P)*g,s,p)/sem(g,s,p)
def rand(n,s,p):
    a=np.array([rng.normal()+1j*rng.normal()])
    for k in range(1,n+1):
        z=rng.normal(size=len(a))+1j*rng.normal(size=len(a))
        z*=(rng.random(len(a))<rng.choice([.05,.3,1]))*2.0**(-k*s)*rng.choice([.3,1,3])
        a=np.stack([a+z,a-z],1).ravel()
    return a
for p in (1,1.3,2,4,10):
    for q in (.3,.8,1.1):
        s=q/p
        if s>=1: continue
        out=[]
        for n in (6,9,12):
            best=0
            for t in range(400):
                g=rand(n,s,p);w=np.cumsum(g)/len(g)
                c=-w[rng.integers(len(w))]+rng.choice([0,.01,.1])*rng.normal()
                best=max(best,ratio(g,c,s,p))
            # hill climbing on the Haar side
            out.append(round(best,2))
            lin=ratio(np.ones(2**n)+0j,-1/3+0j,s,p); out.append(('line',round(lin,2)))
        print('p',p,'sigma*p',q,out,flush=True)
