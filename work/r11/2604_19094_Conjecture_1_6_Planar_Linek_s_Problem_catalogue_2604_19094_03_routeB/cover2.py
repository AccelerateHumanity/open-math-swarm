import pickle,sys
import numpy as np
from math import gcd
f,K,LM,D=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
maxmu=int(sys.argv[5]) if len(sys.argv)>5 else 10**9
G=pickle.load(open(f,'rb'))
def comp(h):
    for k1 in range(h[0]):
        if (1+h[1]*k1)%h[0]==0: return (k1,(1+h[1]*k1)//h[0])
H=[(a,b) for b in range(1,K+1) for a in range(1,b+1) if gcd(a,b)==1]; Hs=set(H); k={h:comp(h) for h in H}
T={}
for M in G:
    p,q,r,t=M; det=p*t-q*r
    if det==0: continue
    for h in H:
        x,y=p*h[0]+q*h[1],r*h[0]+t*h[1]; mu=gcd(x,y); h2=(x//mu,y//mu)
        if h2 not in Hs or mu<2 or mu>maxmu or LM%mu or det%mu: continue
        lam=det//mu
        if abs(lam)>D: continue
        kk=k[h]; z0=p*kk[0]+q*kk[1]; k2=k[h2]; c,rem=divmod(z0-lam*k2[0],h2[0]); assert rem==0
        for d in range(-D,D+1):
            if d==0 or abs(lam*d)>D: continue
            T.setdefault((h2,lam*d),{}).setdefault((mu,(c*d)%LM,(h,d)),(M,c*d))
def allowed(s): # h=(1,1) needs delta>0 (a<=b)
    return not(s[0]==(1,1) and s[1]<0)
states=[s for s in T if allowed(s)]
good={s:np.ones(LM,bool) for s in states}
def step(s,good,cache):
    g=np.zeros(LM,bool)
    for (mu,c,o) in T[s]:
        if o not in good: continue
        if (o,mu) not in cache: cache[o,mu]=good[o].reshape(mu,LM//mu).all(axis=0)
        A=cache[o,mu]
        if A.any():
            idx=np.arange(c%mu,LM,mu); g[idx]|=A[((idx-c)%LM)//mu]
        if g.all(): break
    return g
if __name__=="__main__":
    print(len(states),'states',sum(len(v) for v in T.values()),'trans',flush=True)
    it=0
    while 1:
        cache={}; ng={s:step(s,good,cache)&good[s] for s in good}
        ch=sum(int((good[s]^ng[s]).sum()) for s in good)
        good={s:g for s,g in ng.items() if g.any()}
        it+=1; print(it,'removed',ch,'live',len(good),'full',sum(g.all() for g in good.values()),'mean',np.mean([g.mean() for g in good.values()]) if good else 0,flush=True)
        if ch==0 or not good: break
    full=[s for s in good if good[s].all()]
    print(sorted(full,key=lambda s:(s[0][1],s))[:60])
    pickle.dump(good,open('good.pkl','wb'))
