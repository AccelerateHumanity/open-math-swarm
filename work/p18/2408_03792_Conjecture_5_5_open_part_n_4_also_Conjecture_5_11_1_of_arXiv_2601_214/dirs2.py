# random: F-polynomials, larger exponents, all directions u in box; float64 (coeffs < 2^53 enforced => exact), ratio test with tolerance
import numpy as np,random,sys,time,itertools
from dirs import *
n=int(sys.argv[1]);tm=float(sys.argv[2]);ur=int(sys.argv[3]);mx=int(sys.argv[4]);random.seed(int(sys.argv[5]));N=n+3
allT=[tuple(sorted(t)) for t in tris_all(0,N-1)];reps=sorted({canon(t,N) for t in allT})
def isfan(T): return max(sum(v in e for e in T) for v in range(N))==n
reps=[T for T in reps if not isfan(T)]
us=[u for u in itertools.product(range(-ur,ur+1),repeat=n) if u>(0,)*n and np.gcd.reduce(u)==1]
t0=time.time();cnt=0;best=0
cache={}
while time.time()-t0<tm:
    T=random.choice(reps);C=random.choice(allT);
    _,E,ar=cache.get(T) or cache.setdefault(T,setup(n,T))
    C=[c for c in C if c not in E]
    ex=[random.choice([0,1,1,2,2,3,random.randint(1,mx)]) for _ in C]
    ids=[ideals(c,E,ar) for c in C]
    if sum(e*np.log2(len(i)) for e,i in zip(ex,ids))>52: continue
    m=[sum(e for c,e in zip(C,ex) if cr(c,f)) for f in T]
    sh=tuple(x+1 for x in m)
    if np.prod(sh)>200000: continue
    P=np.zeros(sh);P[(0,)*n]=1
    for e,I in zip(ex,ids):
        for _ in range(e):
            Q=np.zeros(sh)
            for v in I:
                Q[tuple(slice(x,None) for x in v)]+=P[tuple(slice(0,s-x) for s,x in zip(sh,v))]
            P=Q
    cnt+=1
    for u in (us if len(us)<150 else random.sample(us,150)):
        if any(2*abs(x)>=s for x,s in zip(u,sh)): continue
        A=P[tuple(slice(max(0,-2*x),s-max(0,2*x)) for x,s in zip(u,sh))]
        Cc=P[tuple(slice(max(0,2*x),s-max(0,-2*x)) for x,s in zip(u,sh))]
        B=P[tuple(slice(abs(x),s-abs(x)) for x,s in zip(u,sh))]
        X=A*Cc;Y=B*B
        M=X>Y*(1+1e-12)
        if M.any(): print("FAIL",T,ar,C,ex,u,np.argwhere(M)[0],A[M][0],B[M][0],Cc[M][0]);sys.exit()
        with np.errstate(all='ignore'): r=np.nanmax(np.where(X>0,X/Y,0))
        if r>best: best=r;print("best",r,T,C,ex,u,flush=True)
print("done",n,cnt,best)
