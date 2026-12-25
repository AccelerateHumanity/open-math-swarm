import sys,time;from sym import *
nm=sys.argv[4] if len(sys.argv)>4 else 'D4d'
seed,T,K=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]);rng=np.random.default_rng(seed);G=GR[nm];t0=time.time();gb=3.03
def f(x,s=30):
    try:return d((G@x.T).transpose(0,2,1).reshape(-1,3),s,seed=int(rng.integers(1<<30)))
    except Exception:return 0
while time.time()-t0<T:
    def rnd():
        x=rng.normal(size=(K,3));x[0]=[1,0,rng.choice([.3,-.3])];x[1]=[0,0,rng.uniform(.5,2)] if rng.random()<.7 else x[1]
        for r in x[2:]:
            if rng.random()<.5:r[1]=0
        return x
    b,x=max(((f(x),x) for x in (rnd() for _ in range(12))),key=lambda z:z[0]);s=.2;fail=0
    while s>2e-4 and time.time()-t0<T:
        u=x+s*rng.normal(size=x.shape)*(rng.random(x.shape)<.6)*(x!=0);v=f(u)
        if v>b and (v:=min(v,f(u,60)))>b:b,x=v,u;s*=1.3;fail=0
        else:
            fail+=1
            if fail%8==0:s*=.75
    b=f(x,500)
    if b>gb:gb=b;print(nm,K,round(b,6),np.round(x,5).tolist(),flush=True)
