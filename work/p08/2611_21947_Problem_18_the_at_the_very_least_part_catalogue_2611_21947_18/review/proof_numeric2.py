"""More starts for M, and the polytope conv(+-e_i,+-(2,2,2)); upper estimates only."""
import numpy as np, io, contextlib
from scipy.optimize import minimize
from scipy.spatial import ConvexHull
with contextlib.redirect_stdout(io.StringIO()): import proof_numeric as p
S=p.S; rng=np.random.default_rng(11)
print('M',[round(p.run((1,2,3,4),60,rng)[0],8) for _ in range(5)],flush=True)
P=np.array([[1,0,0],[0,1,0],[0,0,1],[2,2,2.]]); h=ConvexHull(np.vstack([P,-P])); F=np.unique(np.round(h.equations[:,:3]/-h.equations[:,3:],9),axis=0)
def cons(q):
    W=q[:9].reshape(3,3); a=(P@np.linalg.inv(W)@S.T).ravel()
    return np.concatenate([q[9]-(S@W@F.T).ravel(),1-a,1+a])
b=[]
for _ in range(500):
    W=rng.normal(size=(3,3)); W*=abs(P@np.linalg.inv(W)@S.T).max(); q=np.append(W.ravel(),(S@W@F.T).max())
    try: r=minimize(lambda q:q[9],q,jac=lambda q:np.eye(10)[9],constraints=dict(type='ineq',fun=cons),method='SLSQP',options=dict(maxiter=400,ftol=1e-13))
    except Exception: continue
    if cons(r.x).min()>-1e-8: b.append(r.x[9])
print('polytope',sorted(np.round(b,6))[:6],len(b))
