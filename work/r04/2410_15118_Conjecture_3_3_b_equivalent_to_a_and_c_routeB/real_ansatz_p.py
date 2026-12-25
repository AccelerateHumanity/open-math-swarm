"""Open real range, intermediate p. C psd, u=sign(g), g~N(0,C). Tests
 Psi = (E||Cu||_p^p - (p/2) E u^T C^p u)/((1-p/2) Tr C^p) >= 1, which would imply the real conjecture for that p."""
import numpy as np
rng=np.random.default_rng(8); res={}
for t in range(1000):
    N=rng.integers(3,11); k=t%4; p=rng.choice([1.5,1.6,1.7,1.8,1.9])
    if k==0: V=np.linalg.qr(rng.normal(size=(N,N)))[0]; l=np.exp(rng.choice([.3,1,3])*rng.normal(size=N))
    elif k==1: V=np.linalg.qr(np.eye(N)+rng.choice([.05,.15,.4])*rng.normal(size=(N,N)))[0]; l=np.where(np.arange(N)<rng.integers(1,N+1),1.,0)
    elif k==2: V=np.linalg.eigh(np.eye(N)-np.ones((N,N))/N)[1]; l=np.r_[0,np.ones(N-1)]
    else: V=np.linalg.qr(np.eye(N)+.1*rng.normal(size=(N,N)))[0]; l=np.exp(rng.normal(size=N))
    l=l/l.max(); g=rng.normal(size=(40000,N))@(V*np.sqrt(l)).T; u=np.sign(g); y=u@V
    v=(np.abs((y*l)@V.T)**p).sum(1)-(p/2)*(y**2@(l**p)); T=(1-p/2)*(l**p).sum()
    res.setdefault((k,p),[]).append(((v.mean()-T)/T,(v.mean()-T)/(v.std()/200+1e-9*T)))
for k in sorted(res): 
    a=np.array(res[k]); i=a[:,0].argmin(); print(k,'min Psi-1 = %.4f (%.1f std err), min z-score %.1f, n=%d'%(a[i,0],a[i,1],a[:,1].min(),len(a)))
