import numpy as np,sys,time,math,os
from bmgrp import *
def orb(m,rng):
    if rng.random()<.35: return np.arange(m)
    for _ in range(20):
        u=int(rng.integers(2,m)) if m>3 else 1
        if math.gcd(u,m)==1:
            l=np.full(m,-1)
            c=0
            for i in range(m):
                if l[i]<0:
                    j=i
                    while l[j]<0: l[j]=c; j=j*u%m
                    c+=1
            if c>=4: return l
    return np.arange(m)
def run2(m,r,b,B,rng,s1=120,s2=1000):
    n=m*r+b; T=np.empty((B,r,r,m))
    for i in range(0,B,20):
        l=orb(m,rng); T[i:i+20]=rng.choice([-1.,1.],(min(20,B-i),r,r,l.max()+1))[...,l]
    X=[T/np.sqrt(n)]+[rng.choice([-1.,1.],s)/np.sqrt(n) for s in ((B,r,b),(B,b,r),(B,b,b))]
    X=list(proj(*X,m)); best=mx(X)*np.sqrt(n); bX=[x.copy() for x in X]
    for stage in (s1,s2):
        for k in range(stage):
            t=(1+(best-1)*(0.9 if k%400<200 else .97))/np.sqrt(n); w=1.6 if k%3 else 1.0
            Y=[]
            for x in X:
                tt=t.reshape((-1,)+(1,)*(x.ndim-1)); Y.append(x+w*(np.clip(x,-tt,tt)-x))
            X=list(proj(*Y,m)); c=mx(X)*np.sqrt(n); i=c<best-1e-10
            best[i]=c[i]
            for y,x in zip(bX,X): y[i]=x[i]
        o=np.argsort(best)[:max(4,B//25)]; best=best[o]; bX=[x[o] for x in bX]; X=[x.copy() for x in bX]
    return best,bX
if __name__=="__main__":
    T0=float(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2]))
    for n in map(int,sys.argv[3:]):
        res={}; t0=time.time(); f=f"best_{n}.npy"
        glob=np.abs(np.load(f)).max() if os.path.exists(f) else 9
        conf=[(m,(n-b)//m,b) for b in (0,1,2) for m in range(3,n+1) if (n-b)%m==0 and (n-b)//m+b<=4]
        while time.time()-t0<T0:
            m,r,b=conf[rng.integers(len(conf))]
            be,X=run2(m,r,b,400,rng)
            if be[0]<res.get((m,r,b),9): res[m,r,b]=be[0]
            if be[0]<glob: glob=be[0]; np.save(f,dense(X,0,m)*np.sqrt(n))
        print(n,round(float(glob),4),sorted((round(float(v),4),k) for k,v in res.items())[:4],flush=True)
