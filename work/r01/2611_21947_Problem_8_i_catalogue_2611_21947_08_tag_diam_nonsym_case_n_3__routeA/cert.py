# cell certificates: on P_0x..xP_3 (simplices in K) find affine maps w_i:P_i->K with
# 2 det V + sum_i det(V; i<-w_i(v_i)) <= -eps det V at all vertex tuples (multi-affine => everywhere)
import numpy as np,itertools,time,sys
import highspy
from scipy.optimize import linprog
import scipy.sparse as sp
from dt import hull
TUP=np.array(list(itertools.product(range(4),repeat=4)))
D0=0.
def lp(P,F):  # P: 4x4x3 , F: facets n.x<=o
    V=np.stack([P[i][TUP[:,i]] for i in range(4)],1); V=np.concatenate([V,np.ones((256,4,1))],2) #256x4x4
    dt=np.linalg.det(V)
    # cofactor rows: det(V;i<-w)=C[i].w
    C=np.zeros((256,4,4))
    for i in range(4):
        for c in range(4):
            r=[a for a in range(4) if a!=i];cc=[a for a in range(4) if a!=c]
            C[:,i,c]=(-1)**(i+c)*np.linalg.det(V[:,r][:,:,cc])
    A=np.zeros((256,49));b=-2*dt-C[:,:,3].sum(1)
    for i in range(4):
        for c in range(3):
            A[np.arange(256),(i*4+TUP[:,i])*3+c]+=C[:,i,c]
    A[:,48]=dt-D0
    nf=len(F);A2=np.zeros((16*nf,49));b2=np.tile(F[:,3],16)
    for q in range(16):A2[q*nf:(q+1)*nf,q*3:q*3+3]=F[:,:3]
    c=np.zeros(49);c[48]=-1
    r=linprog(c,np.r_[A,A2],np.r_[b,b2],bounds=[(None,None)]*48+[(-1,20)],method='highs')
    return (-r.fun if r.status==0 else -9),(r.x[:48].reshape(4,4,3) if r.status==0 else None),r
if __name__=='__main__':
    s=2**-.5;h=3.6
    w=np.array([(1,0,1),(0,1,1),(-1,0,1),(0,-1,1),(s,s,-1),(-s,s,-1),(-s,-s,-1),(s,-s,-1),(0,0,h),(0,0,-h)]);w[:,2]/=2
    from scipy.spatial import ConvexHull
    H=ConvexHull(w);F=np.c_[H.equations[:,:3],-H.equations[:,3]]
    T=[np.r_[[[0,0,0]],w[t]] for t in H.simplices];print(len(T))
    rng=np.random.default_rng(0);res=[];t0=time.time()
    for k in range(150):
        ix=rng.integers(len(T),size=4);e,_,_=lp(np.array([T[i] for i in ix],float),F);res.append(e)
    res=np.array(res);print(time.time()-t0,np.round(np.sort(res),4)[::6],(res>1e-6).mean())
