# search for Var(M_phi f)>Var(f), phi a mixture of 2 centred indicators, f a step function
import numpy as np,sys
rng=np.random.default_rng(int(sys.argv[1]))
def setup(n,w,r,h=0.25,nt=260):
    # cells [0,n); sample x
    xs=np.arange(-n*0.5,1.5*n+1e-9,h)+0.0
    ts=np.geomspace(0.02,4*n,nt)
    K=np.zeros((len(xs),nt,n))
    for wi,ri in zip(w,r):
        R=ts*ri
        lo=xs[:,None]-R; hi=xs[:,None]+R
        for j in range(n):
            K[:,:,j]+=wi*np.clip(np.minimum(hi,j+1)-np.maximum(lo,j),0,None)/(2*R)
    return xs,K
def var(f,K):
    m=(K@f).max(1); return np.abs(np.diff(m)).sum()+m[0]+m[-1]
def vf(f): return np.abs(np.diff(np.concatenate([[0],f,[0]]))).sum()
import time
T0=time.time(); best=0
while time.time()-T0<float(sys.argv[2]):
    n=int(rng.integers(5,14)); k=rng.integers(1,4)
    r=np.concatenate([[1],np.exp(rng.uniform(0,4,k-1))]); w=rng.dirichlet(np.ones(k))
    xs,K=setup(n,w,r)
    for rep in range(4):
        f=rng.random(n)*(rng.random(n)<.6)+1e-9; v=var(f,K)/vf(f); s=.4
        for it in range(250):
            g=f.copy(); idx=rng.random(n)<.3; g[idx]=np.clip(g[idx]+s*rng.standard_normal(idx.sum()),0,None)
            if vf(g)<1e-6: continue
            u=var(g,K)/vf(g)
            if u>v: f,v=g,u
            else: s=max(s*.985,.01)
        if v>best: best=v; print('%.6f'%v,n,np.round(w,3),np.round(r,3),np.round(f/f.max(),3).tolist(),flush=True)
