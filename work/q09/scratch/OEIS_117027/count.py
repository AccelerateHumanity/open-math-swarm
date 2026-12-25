# sign counts of a(n)=p_{4n-3}p_{4n}-p_{4n-2}p_{4n-1}
import numpy as np
M=2*10**9; seg=2*10**7
r=int(M**.5)+1
s=np.ones(r+1,bool); s[:2]=0
for i in range(2,int(r**.5)+1):
    if s[i]: s[i*i::i]=0
base=np.nonzero(s)[0]
carry=np.array([],dtype=np.int64); P=Z=G=N=0; T=0; exc=[]; nxt=10**4
for lo in range(0,M,seg):
    b=np.ones(seg,bool)
    if lo==0: b[:2]=0
    for p in base:
        p=int(p)
        if p*p>=lo+seg: break
        b[max(p*p,(lo+p-1)//p*p)-lo::p]=0
    q=np.concatenate([carry,np.nonzero(b)[0].astype(np.int64)+lo])
    k=len(q)//4*4; carry=q[k:]; q=q[:k].reshape(-1,4)
    g=q-q[:,:1]
    # det = p*(g3-(g1+g2')) - g1*g2 exact, using offsets
    d=q[:,0]*(g[:,3]-g[:,1]-g[:,2])-g[:,1]*g[:,2]
    e=g[:,3]-g[:,1]-g[:,2]
    bad=(d>0)!=(e>0)
    exc+= [tuple(map(int,x)) for x in q[bad]]
    P+=int((d>0).sum()); N+=int((d<0).sum()); Z+=int((d==0).sum()); T+=int((e==0).sum())
    x=lo+seg
    if x in (2*10**7,10**8,2*10**8,5*10**8,10**9,2*10**9): print(x,P,N,Z,'ratio',P/N,'tie fraction',T/(P+N+Z),flush=True)
print('blocks where sign differs from gap rule',exc)
