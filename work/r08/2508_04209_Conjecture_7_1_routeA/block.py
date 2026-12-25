# random "block" graphs: blocks are cliques/independent sets, pairs of blocks joined completely/empty; all k
import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]))
def slack(N,B):
    m=len(N);n=N.sum();d=B@N-np.diag(B)
    S=np.sqrt(N);Q=np.diag(d+np.diag(B)).astype(float)-S[:,None]*B*S[None,:]
    ev=[np.linalg.eigvalsh(Q)];de=[]
    for i in range(m):
        ev.append(np.full(N[i]-1,d[i]+B[i,i],float));de.append(np.full(N[i],d[i]))
    ev=np.sort(np.concatenate(ev))[::-1];de=np.sort(np.concatenate(de))[::-1]
    E=de.sum()/2;k=np.arange(1,n+1);
    c=np.cumsum(de);nk=np.searchsorted(-de,-k,side='left') # number of d>k
    top=np.where(nk>=k,k*k,k*np.minimum(nk,k)+c-np.r_[0,c][np.minimum(nk,k)])
    s=E+k/2+top/2-np.cumsum(ev);j=s.argmin();return s[j],j+1
W=9
import time;T=time.time();cnt=0
while time.time()-T<float(sys.argv[2]):
    m=rng.integers(2,9);N=np.maximum(1,np.round(np.exp(rng.random(m)*rng.choice([1.5,3,4.5])))).astype(int)
    B=(rng.random((m,m))<rng.random()).astype(int);B=np.triu(B);B=B+np.triu(B,1).T
    b=slack(N,B)
    for it in range(150):
        N2=N.copy();B2=B.copy()
        for _ in range(rng.integers(1,3)):
            i,j=rng.integers(0,m,2)
            if rng.random()<.35:B2[i,j]^=1;B2[j,i]=B2[i,j]
            elif rng.random()<.5:N2[i]=max(1,N2[i]+rng.choice([-1,1]))
            else:N2[i]=max(1,int(N2[i]*np.exp(rng.normal()*.5)))
        if N2.sum()>400:continue
        c=slack(N2,B2);cnt+=1
        if c[0]<=b[0]+rng.exponential(.02):b,N,B=c,N2,B2
        if c[0]<W-1e-9:W=c[0];print(c,N2.tolist(),B2.tolist(),flush=True)
print('done',cnt,W)
