# worst planar C for isosceles / right triangles. inscribed size via support-LP: T(shape with outer normals n_k, vertices q_k) ; s*T+t in C
import numpy as np, sys
from scipy.spatial import ConvexHull
from scipy.optimize import minimize
rng=np.random.default_rng(5)
# max s: H_i.(s q_k + t)<=h_i  => s*g_i + H_i.t<=h_i, g_i=max_k H_i.q_k. LP in 3 vars with m constraints: brute dual over triples (vectorised over shapes)
import itertools
def ratio(P,shape,G):
    h=ConvexHull(P); H=h.equations[:,:2]; c=-h.equations[:,2]; m=len(H)
    Q=shape(*G)              # (N,3,2)
    e=np.roll(Q,-1,1)-Q; nn=np.stack([e[...,1],-e[...,0]],-1); 
    off=(nn*Q).sum(-1); area2=np.abs(e[:,0,0]*e[:,1,1]-e[:,0,1]*e[:,1,0]); sg=np.sign(e[:,0,0]*e[:,1,1]-e[:,0,1]*e[:,1,0])[:,None]
    sup=np.einsum('nkd,pd->nkp',nn*sg[...,None],P).max(-1)
    outer=sup.sum(1)/ (off*sg).sum(1)   # sum of n_k=0 -> scale
    g=np.einsum('md,nkd->nmk',H,Q).max(-1)
    inner=np.full(len(Q),np.inf)
    for t in list(itertools.combinations(range(m),3)):
        M=np.vstack([H[list(t)].T,np.ones(3)])
        if abs(np.linalg.det(M))<1e-9: continue
        l=np.linalg.solve(M,[0,0,1]);
        if l.min()<-1e-12: continue
        inner=np.minimum(inner,(l@c[list(t)])/(g[:,list(t)]@l))
    for i,j in itertools.combinations(range(m),2):
        if np.linalg.norm(H[i]+H[j])<1e-9: inner=np.minimum(inner,(c[i]+c[j])/(g[:,i]+g[:,j]))
    return outer/inner
def iso(th,ph): # apex half-angle ph
    d=np.stack([np.cos(th),np.sin(th)],-1); p=np.stack([-np.sin(th),np.cos(th)],-1)
    return np.stack([0*d,d*np.cos(ph)[:,None]+p*np.sin(ph)[:,None],d*np.cos(ph)[:,None]-p*np.sin(ph)[:,None]],1)
def right(th,ph):
    d=np.stack([np.cos(th),np.sin(th)],-1); p=np.stack([-np.sin(th),np.cos(th)],-1)
    return np.stack([0*d,d*np.cos(ph)[:,None],p*np.sin(ph)[:,None]],1)
def best(P,shape,N1=120,N2=45):
    a,b=np.meshgrid(np.linspace(0,2*np.pi,N1,endpoint=False),np.linspace(.02,np.pi/2-.02,N2)); G=(a.ravel(),b.ravel())
    r=ratio(P,shape,G); i=np.argsort(r)[:3]; v=r[i[0]]
    for k in i:
        d1,d2=2*np.pi/N1,1.5/N2; c1,c2=G[0][k],G[1][k]
        for _ in range(7):
            x,y=np.meshgrid(c1+np.linspace(-d1,d1,9),np.clip(c2+np.linspace(-d2,d2,9),1e-3,np.pi/2-1e-3)); rr=ratio(P,shape,(x.ravel(),y.ravel())); q=rr.argmin(); c1,c2=x.ravel()[q],y.ravel()[q]; v=min(v,rr[q]); d1/=3; d2/=3
    return v
for name,sh in(('iso',iso),('right',right)):
    t=2*np.pi*np.arange(5)/5; F=np.c_[np.cos(t),np.sin(t)]
    print(name,'triangle',best(F[[0,2,3]],sh),'square',best(np.array([[0,0],[1,0],[1,1],[0,1.]]),sh),'pent',best(F,sh),flush=True)
    top=(0,None)
    for rs in range(6):
        k=[3,4,5,5,6,4][rs]; P=rng.normal(size=(k,2)); v=best(P,sh); s=.4
        for it in range(150):
            Q=P+rng.normal(size=P.shape)*s
            try: w=best(Q,sh)
            except Exception: continue
            if w>v: v,P=w,Q
            else: s=max(s*.97,1e-3)
        print(name,k,v,np.round(P,3).tolist(),flush=True)
