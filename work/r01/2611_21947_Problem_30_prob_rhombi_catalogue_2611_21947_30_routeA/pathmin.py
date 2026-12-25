# numerical value of the ratio for the path tetrahedron 0,e1,e1+e2,e1+e2+e3 and some relatives:
# for given frame Q and half axes r: ratio = min_t max_j |Q^T(v_j-t)|_{1,1/r} / s, where s r inscribed: sum_j s*max_i r_i|<u_j,e_i>| = 1
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.spatial.transform import Rotation as Ro
rng=np.random.default_rng(0)
def ratio(V,p):
    Q=Ro.from_rotvec(p[:3]).as_matrix(); r=np.exp(np.r_[p[3:5],0])
    U=np.linalg.inv(np.c_[V,np.ones(4)])[:3].T
    s=1/np.abs(U@Q*r).max(1).sum()          # largest s with s*R in T (centre: lambda_j(c)=m_j)
    W=V@Q/r                                  # columns = scaled coordinates
    # min mu: sum_i |W_ji - t_i|<=mu  (8 signs per vertex)
    S=np.array(np.meshgrid(*[[-1,1]]*3)).reshape(3,-1).T
    A=[];b=[]
    for j in range(4):
        for sg in S: A.append(np.r_[-sg,-1]);b.append(-sg@W[j])
    res=linprog([0,0,0,1],A_ub=A,b_ub=b,bounds=[(None,None)]*4)
    return res.fun/s
Vs={"path":[[0,0,0],[1,0,0],[1,1,0],[1,1,1]],"path123":[[0,0,0],[1,0,0],[1,2,0],[1,2,3]],"cube":[[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],
"obt":[[0,0,0],[4,0,0],[5,1,0],[9,1,3]]}
for n,V in Vs.items():
    V=np.array(V,float);best=[]
    for k in range(40):
        p=np.r_[rng.normal(size=3)*1.5,rng.normal(size=2)*.5]
        r=minimize(lambda p:ratio(V,p),p,method="Nelder-Mead",options=dict(maxfev=900,xatol=1e-7,fatol=1e-9)); best.append((r.fun,tuple(np.round(r.x,4))))
    best.sort(); print(n,[round(b[0],5) for b in best[:8]],best[0][1],flush=True)
