# point process {x/h : (x,h) in L, 1<=h<=c}, L Haar-random unimodular lattice in R^3 (Hecke points mod prime P): collinear triples, counts
import numpy as np
from collections import Counter
rng=np.random.default_rng(2); P=1000003
def lll(B):
    B=B.copy()
    for _ in range(400):
        B=B[np.argsort((B**2).sum(1))]; ch=False
        for i in (1,2):
            for j in range(i):
                m=round(B[i]@B[j]/(B[j]@B[j]))
                if m: B[i]-=m*B[j]; ch=True
        if not ch:
            return B
    return B
R=0.9;c=3.; G=np.array(np.meshgrid(*[range(-14,15)]*3)).reshape(3,-1).T
cnt=[];col=0;three=0
for t in range(4000):
    a,b=rng.integers(0,P,2)
    B=np.array([[P,0,0],[a,1,0],[b,0,1]],float)[:, :]/P**(1/3)
    B=lll(B); v=G@B; 
    v=v[(v[:,2]>=1)&(v[:,2]<=c)]; z=v[:,:2]/v[:,2:]
    k=(np.abs(z)<=R/2).all(1); z=np.unique(np.round(z[k],9),axis=0); m=len(z); cnt.append(m)
    if m>=3:
        three+=1; f=False
        for i in range(min(m,25)):
            for j in range(i):
                for l in range(j):
                    if abs(np.linalg.det(np.array([z[i]-z[l],z[j]-z[l]])))<1e-8: f=True
        col+=f
cnt=np.array(cnt); print('mean',cnt.mean(),'var',cnt.var(),'P0',(cnt==0).mean(),'Poisson P0',np.exp(-cnt.mean()),'samples with >=3 pts',three,'with collinear triple',col)
