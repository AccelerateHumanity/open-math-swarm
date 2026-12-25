import numpy as np
from scipy.optimize import minimize
from scipy.spatial import ConvexHull
rng=np.random.default_rng(3); pi=np.pi
# Problem 19: d(P,P_m) = min over 0-symmetric parallelograms
for m in (6,8,10,12,14,18,20,22,26):
    t=2*pi*np.arange(m)/m; V=np.c_[np.cos(t),np.sin(t)]; H=np.c_[np.cos(t+pi/m),np.sin(t+pi/m)]/np.cos(pi/m)
    def lam(a,b):
        A=np.stack([np.cos(a),np.sin(a)],-1); B=np.stack([np.cos(b),np.sin(b)],-1)
        A/= (A@H.T).max(-1,keepdims=True); B/=(B@H.T).max(-1,keepdims=True)
        D=A[...,0]*B[...,1]-A[...,1]*B[...,0]
        al=(V[:,0]*B[...,1:2]-V[:,1]*B[...,0:1])/D[...,None]; be=(A[...,0:1]*V[:,1]-A[...,1:2]*V[:,0])/D[...,None]
        return (abs(al)+abs(be)).max(-1)
    a,b=np.meshgrid(np.linspace(0,2*pi/m,181),np.linspace(.3,2.8,2501)); L=lam(a,a+b)
    idx=np.argsort(L.ravel())[:200:10]; best=9
    for i in idx:
        o=minimize(lambda x:float(lam(np.array(x[0]),np.array(x[1]))),[a.ravel()[i],(a+b).ravel()[i]],method='Nelder-Mead',options=dict(xatol=1e-11,fatol=1e-13)); best=min(best,o.fun)
    f=None
    if m%8==2: j=(m-2)//8; q=2*j*pi/m; f=.5/np.cos(q)+np.cos(q)
    if m%8==6: j=(m-6)//8; f=np.sin((2*j+2)*pi/m)/np.sin((4*j+2)*pi/m)+np.cos((2*j+2)*pi/m)
    if m%8==4: f=2**.5*np.cos(pi/m)
    if m%8==0: f=2**.5
    print('P19',m,best,f,flush=True)
