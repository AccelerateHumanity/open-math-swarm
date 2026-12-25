"""Reviewer check, written from the paper's text only (coordinates: line DE is the x-axis, C above it).
For each p: random triangles and C1 above DE; K, L, M, A, B from their definitions. Looks for violations
of the inequality with A, B strictly inside the sides and acute angles at D, E, and tests the p=1 case."""
import numpy as np
rng=np.random.default_rng(1)
def J(p,x,y): return x*y if p==0 else (x**p+y**p)**(1/p)
def run(p,n=4_000_000):
    cx=rng.uniform(0,1,n); cy=np.exp(rng.uniform(np.log(.003),np.log(3),n))
    C=np.stack([cx,cy],1); D=np.zeros((n,2)); E=np.tile([1.,0.],(n,1))
    r=np.hypot(cx,cy); s=np.hypot(cx-1,cy)
    q=(r/s)**p; K=np.stack([q/(1+q),np.zeros(n)],1)
    def foot(P,Q):
        w=Q-P; return P+w*(((K-P)*w).sum(1)/(w*w).sum(1))[:,None]
    A=C-(foot(C,D)-D); B=C-(foot(C,E)-E)
    ok=(A[:,1]>0)&(B[:,1]>0)&(A[:,1]<cy)&(B[:,1]<cy)
    # C1: close to A or B, or anywhere above
    base=np.where(rng.random((n,1))<.5,A,B); sc=np.exp(rng.uniform(np.log(1e-5),0,n))*cy
    th=rng.uniform(0,2*np.pi,n); C1=base+np.stack([sc*np.cos(th),sc*np.sin(th)],1)
    ok&=(C1[:,1]>A[:,1])&(C1[:,1]>B[:,1])
    with np.errstate(all='ignore'):
        l1=np.hypot(*(A-C1).T)*C1[:,1]/(C1[:,1]-A[:,1]); l2=np.hypot(*(B-C1).T)*C1[:,1]/(C1[:,1]-B[:,1])
        g=(J(p,l1,l2)-J(p,r,s))/J(p,r,s)
    g=np.where(ok,g,np.inf); i=np.argmin(g)
    print(f"p={p}: admissible {ok.sum()}, min relative gap {g[i]:.3e}, C={C[i]}, C1={C1[i]}, violations {(g<-1e-9).sum()}",flush=True)
for p in [1,2,3,1.5,.5,0,-.5,-1,-3]: run(p)
