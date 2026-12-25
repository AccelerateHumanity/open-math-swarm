# test explicit multipliers a_i=L_i^2+m L_i+c P, b_j=K_j^2+m K_j[K_j>=m_j/2]  (normalised S=T=1)
import numpy as np,sys
from scipy.optimize import minimize
def dec(t):
    # returns L (4), K(3), m_j(3), w(4); constraints S=T=1, L_max<=1/2, K_j<=m_j
    L=np.exp(np.clip(t[:4],-25,25)); L=L/L.sum()
    o=np.argmax(L)
    if L[o]>.5:
        R=np.delete(np.arange(4),o); L[R]*=.5/L[R].sum(); L[o]=.5
    A=[(0,1,2,3),(0,2,1,3),(1,2,0,3)]
    mj=np.array([min(L[i]+L[j],L[k]+L[l]) for i,j,k,l in A]);G=max(mj.sum()-1,0)
    s=np.exp(np.clip(t[4:7],-25,25)); s/=s.sum(); d=np.minimum(G*s,mj)
    K=mj-d; K=K/K.sum() if K.sum()<1 else K
    w=t[7:10]; w=np.r_[w,-w.sum()]
    return L,K,mj,w
def f(t,r,m,c,full=False):
    L,K,mj,w=dec(t)
    if K.sum()>1+1e-9 or np.any(K>mj+1e-12): return 0
    K=np.maximum(K,1e-14)
    p=np.array([w[0]+w[1],w[0]+w[2],w[1]+w[2]])
    P=(K**2).sum()-(L**2).sum(); P=max(P,0)
    a=L**2+m*L+c*P; b=K**2+m*K*(K>=mj/2)
    A=(a*np.abs(w/L)**r).sum();B=(b*np.abs(p/K)**r).sum()
    if full: print(L,K,w,P)
    return (A-B)/A
rng=np.random.default_rng(0)
for r in [2,1.999,1.99,1.95,1.9]:
  for m in [.005,.02,.05,.1]:
    best=(9,None)
    for c in [1/8]:
      for tr in range(250):
        t=rng.standard_normal(10)*np.r_[np.ones(7)*rng.choice([.5,2,4]),np.ones(3)]
        if rng.random()<.6:
            L,K,mj,w=dec(t); o=np.argmax(L); w=L.copy()*np.exp(rng.choice([0,.1,1])*rng.standard_normal(4)); w[o]=0; w[o]=-w.sum(); t[7:]=w[:3]
        x=minimize(f,t,args=(r,m,c),method='Nelder-Mead',options=dict(maxiter=2500,xatol=1e-10,fatol=1e-14))
        if x.fun<best[0]: best=(x.fun,x.x)
    print(r,m,'%.3e'%best[0],flush=True)
    if best[0]<-1e-6: f(best[1],r,m,c,True)
