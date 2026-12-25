import numpy as np,sys,time,math,os
from bmgrp import *
C=1.125
def pj(X,m): # X (B,2,m) -> |a^|^2+|b^|^2 = 1
    F=np.fft.rfft(X,axis=2); s=np.sqrt((np.abs(F)**2).sum(1,keepdims=True)); return np.fft.irfft(F/s,m,axis=2)
def go(m,B,rng,its,tgt,sym):
    n=2*m; X=rng.choice([-1.,1.],(B,2,m)).astype(float)
    if sym:
        i=(-np.arange(m))%m; X=np.where(np.arange(m)<=i,X,X[:,:,i])
    X=pj(X,m); best=np.abs(X).max((1,2))*n**.5; bX=X.copy()
    for st,it in enumerate(its):
        for k in range(it):
            t=((1+(best-1)*(.9 if k%400<200 else .97))/n**.5)[:,None,None]; w=1.6 if k%3 else 1.
            X=pj(X+w*(np.clip(X,-t,t)-X),m); c=np.abs(X).max((1,2))*n**.5; i=c<best-1e-10; best[i]=c[i]; bX[i]=X[i]
        o=np.argsort(best)[:max(3,B//(20**(st+1)))]; best=best[o];bX=bX[o];X=bX.copy()
        if best[0]<tgt: break
    return best[0],bX[0]
r=lambda n,k:(C*n**.5-1)/(n-k)**.5
T={22:C,26:C,34:C,46:C,52:C,94:C,118:C,92:r(93,1),100:r(101,1),116:r(117,1),154:r(155,1),156:r(157,1),170:r(171,1),172:r(173,1),184:r(185,1),186:r(187,1),188:min(r(189,1),r(190,2)),268:r(269,1),292:r(293,1),344:r(345,1),476:min(r(477,1),r(478,2)),536:r(538,2)}
if __name__=="__main__":
    TT=float(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2]))
    for n in map(int,sys.argv[3:]):
        t0=time.time(); g=9
        while time.time()-t0<TT and g>T.get(n,1)-.002:
            b,x=go(n//2,400,rng,(150,1000,6000),T.get(n,1)-.002,rng.random()<.5)
            if b<g: g=b; np.save(f"two_{n}.npy",x*n**.5)
        print(n,round(float(g),4),'need',round(T.get(n,1),4),'OK' if g<T.get(n,1) else '--',flush=True)
