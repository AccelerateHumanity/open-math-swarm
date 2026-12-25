# Independent numerical sanity checks (not a proof).
# d_ctr(T,M): simplex with barycentric functions b_j(x)=c_j+y_j(x). M in T iff |y_j|<=c_j on the g_i.
# T in lam*M iff h(v_j)<=lam for each facet normal h of M; facets of M computed exactly.
import numpy as np, itertools, sys
from fractions import Fraction as F
from scipy.optimize import minimize
g=[(1,0,0),(0,1,0),(0,0,1),(2,2,2)]
P=g+[tuple(-x for x in p) for p in g]
def solve(ps):
    A=np.array(ps,float)
    if abs(np.linalg.det(A))<1e-9: return None
    return np.linalg.solve(A,np.ones(3))
H=set()
for t in itertools.combinations(P,3):
    h=solve(t)
    if h is not None and max(np.dot(h,p) for p in P)<1+1e-9: H.add(tuple(np.round(h,9)+0.0))
H=np.array(sorted(H)); print("facet normals",len(H)); print(H)
G=np.array(P,float)
rng=np.random.default_rng(12345)
def cons(x):
    V=x[:12].reshape(4,3); W=np.c_[np.ones(4),V]
    if abs(np.linalg.det(W))<1e-10: return -np.ones(32+4*len(H))
    b=np.c_[np.ones(8),G]@np.linalg.inv(W)
    return np.r_[b.ravel(),(x[12]-V@H.T).ravel()]
vals=[]
for s in range(150):
    V=rng.normal(size=(4,3)); V-=V.mean(0); 
    b=np.c_[np.ones(8),G]@np.linalg.inv(np.c_[np.ones(4),V]); V*=4*abs(b-.25).max()*1.05
    r=minimize(lambda x:x[12],np.r_[V.ravel(),(V@H.T).max()],jac=lambda x:np.eye(13)[12],constraints=[dict(type='ineq',fun=cons)],method='SLSQP',options=dict(maxiter=500,ftol=1e-12))
    if cons(r.x).min()>-1e-7: vals.append((r.fun,r.x))
vals.sort(key=lambda t:t[0]); print("best",[round(v[0],6) for v in vals[:8]],"feasible runs",len(vals))
x=vals[0][1]; print("vertices",x[:12].reshape(4,3).tolist(),"min slack",cons(x).min())
