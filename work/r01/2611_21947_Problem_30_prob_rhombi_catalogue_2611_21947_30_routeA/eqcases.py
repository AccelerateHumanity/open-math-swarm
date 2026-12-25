# list simplices W with vertices on bd(3 B_1^3) containing a translate of B_1^3 (equality case)
import numpy as np, itertools
from scipy.optimize import least_squares
rng=np.random.default_rng(1)
faces=[f for f in itertools.product((-1,0,1),repeat=3) if any(f)]
def orbit_rep(p):
    best=None
    for pi in itertools.permutations(range(3)):
        for s in itertools.product((-1,1),repeat=3):
            q=tuple(sorted(tuple(s[i]*f[pi[i]] for i in range(3)) for f in p))
            if best is None or q<best: best=q
    return best
reps={orbit_rep(p) for p in itertools.combinations_with_replacement(faces,4)}
print(len(reps),"patterns",flush=True)
def build(p,z):
    W=np.zeros((4,3));k=0
    for j,f in enumerate(p):
        S=[i for i in range(3) if f[i]]
        a=np.exp(np.r_[0,z[k:k+len(S)-1]]);k+=len(S)-1
        a=3*a/a.sum()
        for i,x in zip(S,a): W[j,i]=f[i]*x
    return W
def grads(W):
    return np.linalg.inv(np.c_[W,np.ones(4)])[:3].T
found={}
for p in sorted(reps):
    nz=sum(sum(map(abs,f))-1 for f in p)
    def F(z):
        W=build(p,z)
        try:G=grads(W)
        except np.linalg.LinAlgError:return np.ones(nz+1)*10
        r=[]
        for j,f in enumerate(p):
            S=[i for i in range(3) if f[i]]
            for i in S[1:]: r.append(G[j,i]*f[i]-G[j,S[0]]*f[S[0]])
        return np.clip(np.nan_to_num(np.array(r+[0.])),-1e3,1e3)
    for tr in range(1 if nz==0 else 25):
        z=rng.normal(size=nz)*1.0
        if nz:
            s=least_squares(F,z,xtol=1e-14,ftol=1e-14,gtol=1e-14,max_nfev=150)
            if np.abs(s.fun).max()>1e-9: continue
            z=s.x
            if np.abs(z).max()>12: continue
        W=build(p,z)
        if abs(np.linalg.det(np.c_[W,np.ones(4)]))<1e-6: continue
        G=grads(W); m=np.abs(G).max(1)
        if abs(m.sum()-1)>1e-7: continue
        key=tuple(np.round(W+0.,4).ravel())
        if key in found: continue
        J=np.zeros((0,0)); dim=0
        if nz:
            J=np.array([(F(z+1e-5*e)-F(z-1e-5*e))/2e-5 for e in np.eye(nz)]).T
            dim=nz-np.linalg.matrix_rank(J,tol=1e-6)
        found[key]=1
        print(p,"dim",dim,"\n",np.round(W,5).tolist(),"m",np.round(m,5).tolist(),flush=True)
print(len(found))
