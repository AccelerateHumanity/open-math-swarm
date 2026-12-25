# outer random hill climb over point sets: python3 opt.py n N seed seconds [init]
import sys,time;from dt import *
n,N,seed,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
rng=np.random.default_rng(seed);t0=time.time();gb=0
def f(w,s=24):
    try:return d(w,s,seed=int(rng.integers(1<<30)))
    except Exception:return 0
while time.time()-t0<T:
    c=[(lambda w:(f(w),w))(rng.normal(size=(N,n))*(1 if rng.random()<.5 else 1)) for _ in range(30)]
    c=[(b,w/np.linalg.norm(w,axis=1)[:,None]) for b,w in c]; c=[(f(w),w) for b,w in c]
    b,w=max(c,key=lambda x:x[0]);s=.3;fail=0
    while s>3e-4 and time.time()-t0<T:
        m=rng.random((N,1))<rng.choice([.2,.5,1]);u=w+s*rng.normal(size=w.shape)*m
        v=f(u)
        if v>b and (v2:=min(v,f(u,60)))>b:b,w=v2,u;s*=1.3;fail=0
        else:
            fail+=1
            if fail%8==0:s*=.8
    b=f(w,400);
    if b>gb:gb=b;print(n,N,seed,round(b,6),round(time.time()-t0),np.round(w,4).tolist(),flush=True)
