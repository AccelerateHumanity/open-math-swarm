"""Check of the paper's quantity directly from Definition 9 (no use of the proof's formula F).
For a fixed orthonormal frame b: maximise s=1/l over boxes P(c,r) inside T with T inside a translate of l*P,
i.e. 2*l*r_i >= width_i. Taking r_i >= s*width_i/2 this is a linear program in (c,r,s)."""
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.spatial.transform import Rotation as R
V=np.array([[0,0,0],[2,2,1],[0,-1,-1],[1,0,0]],float)
Q=np.array([[0,1,-1],[0,1,-2],[1,-2,2],[-1,0,1]],float); q0=np.array([0,0,0,1.])
assert all(sorted(np.round(Q@v+q0,9))==[0,0,0,1] for v in V)
def ratio(B):
    p=V@B.T; w=p.max(0)-p.min(0)
    A=np.vstack([np.hstack([-Q,np.abs(Q@B.T),np.zeros((4,1))]),
                 np.hstack([np.zeros((3,3)),-np.eye(3),w[:,None]/2])])
    r=linprog([0]*6+[-1],A_ub=A,b_ub=np.r_[q0,np.zeros(3)],bounds=[(None,None)]*3+[(0,None)]*4)
    return 1/r.x[6]
f=lambda x:ratio(R.from_rotvec(x).as_matrix())
rng=np.random.default_rng(7)
X=sorted((R.random(random_state=rng).as_rotvec() for _ in range(1500)),key=f)
best=min((minimize(f,x,method='Nelder-Mead',options=dict(xatol=1e-8,fatol=1e-10,maxiter=600)) for x in X[:12]),key=lambda o:o.fun)
print("minimum over frames",best.fun,"53/17 =",53/17); print(R.from_rotvec(best.x).as_matrix())
B=np.array([[0,2,-3],[2,3,2],[13,-6,-4]],float); B/=np.linalg.norm(B,axis=1)[:,None]
print("frame of the write-up",ratio(B))
