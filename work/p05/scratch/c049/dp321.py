# E[max_{1<=i<=n+1} Y_i]-n for 321-avoiding, by DP on (H_u,H_v,drawdown)
import numpy as np
def step(W,axis):
    # one coordinate: returns (nonrecord part H->H+1, record part H->H+1-a, a>=1, i.e. any 0..H)
    nr=np.zeros_like(W);r=np.flip(np.cumsum(np.flip(W,axis),axis),axis)
    if axis==0: nr[1:]=W[:-1]
    else: nr[:,1:]=W[:,:-1]
    return nr,r
def run(n):
    K=min(n+2,int(6.5*n**.5)+4);Dm=min(n+2,int(5*n**.5)+4)
    W=np.zeros((K,K,Dm));M=np.zeros((K,K,Dm));W[0,0,0]=1
    for j in range(n):
        out=[]
        for A in(W,M):
            nr,r=step(A,0);a=step(nr,1);b=step(r,1)
            out.append((a[0],a[1]+b[0],b[1]))   # +1,0,-1
        (wp,w0,wm),(mp,m0,mm)=out
        W=w0.copy();M=m0.copy()
        W[:,:,1:]+=wm[:,:,:-1];M[:,:,1:]+=mm[:,:,:-1]
        W[:,:,:-1]+=wp[:,:,1:];M[:,:,:-1]+=mp[:,:,1:]
        W[:,:,0]+=wp[:,:,0];M[:,:,0]+=mp[:,:,0]+wp[:,:,0]
        s=W.sum();W/=s;M/=s
    return M[0,0].sum()/W[0,0].sum()
p=None
for n in(3,4,5,25,50,100,200,400,800):
    e=run(n);print(n,e,e/n**.5, "slope",(None if p is None else (e-p[1])/(n**.5-p[0]**.5)), "e-c sqrt n",e-0.9399856*n**.5,flush=True);p=(n,e)
