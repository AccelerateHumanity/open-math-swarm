# psi(u,t)=sum c_jk sin(j u)cos(k om t); |D^3 psi[h,h,h]|<=1 for unit h; maximise a^3 psi_uuu+3ak^2 psi_ut/t at (0,t0)
import numpy as np,sys
from scipy.optimize import linprog
def run(K,om,t0,a,modes=None,n=32,nth=48):
    modes=modes or [(j,k) for j in range(1,K+1) for k in range(0,K+1)]
    u=np.pi*np.arange(-n//2,n//2+1)/n; t=np.pi/om*np.arange(n+1)/n; th=np.pi*np.arange(nth)/nth
    U,T,H=[x.ravel() for x in np.meshgrid(u,t,th,indexing='ij')]; A,B=np.cos(H),np.sin(H)
    col=[];c=[]
    kk=1-a*a
    for j,k in modes:
        w=k*om; s,co=np.sin(j*U),np.cos(j*U); S,C=np.sin(w*T),np.cos(w*T)
        col.append(-A**3*j**3*co*C+3*A*A*B*j*j*w*s*S-3*A*B*B*j*w*w*co*C+B**3*w**3*s*S)
        c.append(-a**3*j**3*np.cos(w*t0)-3*a*kk*j*w*np.sin(w*t0)/t0)
    M=np.array(col).T; act=np.arange(0,len(M),37)
    for _ in range(30):
        r=linprog(-np.array(c),A_ub=np.vstack([M[act],-M[act]]),b_ub=np.ones(2*len(act)),bounds=[(-9,9)]*len(c),method='highs')
        v=abs(M@r.x); bad=np.where(v>1+1e-7)[0]
        if len(bad)==0: break
        act=np.union1d(act,bad[np.argsort(-v[bad])[:1500]])
    return -r.fun/v.max(),dict(zip(modes,np.round(r.x,5)))
if __name__=="__main__":
    for K in (1,2,3):
        best=(0,)
        for om in (.5,.7,1,1.4,2):
            for tt in np.linspace(.2,1,7):
                for a in (.5,.6,.7,.8):
                    v,s=run(K,om,tt*np.pi/om,a,n=12,nth=24)
                    if v>best[0]: best=(v,om,tt,a,s)
        print(K,best,flush=True)
        if K>1: print(' fine',run(K,best[1],best[2]*np.pi/best[1],best[3])[0],flush=True)
