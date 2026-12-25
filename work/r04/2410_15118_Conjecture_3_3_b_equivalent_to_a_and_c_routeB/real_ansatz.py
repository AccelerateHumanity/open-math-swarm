"""Exploration for the open real range, limit p->2. For a density matrix r, z = r^{1/2} u, u = sign(g), g ~ N(0, cov).
Exact average over all sign vectors u is replaced by Monte Carlo. Prints min over test matrices of
Phi = E[z^T log r z - sum z^2 log z^2 + |z|^2 log|z|^2] / E|z|^2 (needed: >= 0), and also max over u."""
import numpy as np, itertools
rng=np.random.default_rng(5)
def phi(l,U,u):
    z=u@((U*np.sqrt(l))@U.T); y=z@U; T=(z*z).sum(1)
    return (y**2@np.log(l)-(z*z*np.log(z*z+1e-300)).sum(1)+T*np.log(T+1e-300)),T
res={}
for t in range(1500):
    N=rng.integers(3,11); k=t%5
    if k==0: V=np.linalg.qr(rng.normal(size=(N,N)))[0]; l=np.exp(rng.choice([.3,1,3])*rng.normal(size=N))
    elif k==1: V=np.linalg.qr(np.eye(N)+rng.choice([.05,.15,.4])*rng.normal(size=(N,N)))[0]; l=np.where(np.arange(N)<rng.integers(1,N+1),1,1e-12)
    elif k==2: V=np.linalg.eigh(np.eye(N)-np.ones((N,N))/N)[1]; l=np.r_[1e-12,np.ones(N-1)]
    elif k==3: V=np.linalg.qr(rng.normal(size=(N,N)))[0]; l=np.where(np.arange(N)<rng.integers(1,N+1),1,1e-12)
    else: V=np.linalg.qr(np.eye(N)+.1*rng.normal(size=(N,N)))[0]; l=np.exp(rng.normal(size=N))
    l=l/l.sum(); allu=np.array(list(itertools.product([1,-1],repeat=int(N)))); a,T=phi(l,V,allu)
    res.setdefault(('max over signs',k),[]).append((a/np.maximum(T,1e-9))[T>1e-9].max())
    res.setdefault(('independent',k),[]).append(a.mean()/T.mean())
    for kap in (.5,1,2):
        g=rng.normal(size=(40000,N))@(V*l**(kap/2)).T; a,T=phi(l,V,np.sign(g)); res.setdefault((f'sign N(0,r^{kap})',k),[]).append(a.mean()/T.mean())
for k in sorted(res,key=str): print(k,'min',round(min(res[k]),5),'fraction<-0.002:',np.mean(np.array(res[k])<-.002).round(3))
