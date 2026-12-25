# sample extremal positions: W (4x3) vertices in l1 ball, U dual, sum_j max_i|U_ji| = 3
import numpy as np, itertools, collections
from scipy.optimize import linprog, minimize
rng=np.random.default_rng(1)
def dual(W):
    A=np.hstack([W,np.ones((4,1))]); I=np.linalg.inv(A)  # lambda_j(x)= (x,1).I[:,j]
    return I[:3,:].T
# given U directions, find best translate+scale: minimise lambda via SLSQP on frames B=(b1,b2,b3)
def f_ext():
    # variables W(12), s: minimise sum M subject to |w_j|_1<=1
    from scipy.optimize import minimize
    x0=rng.normal(size=12)
    x0=(x0.reshape(4,3)/np.abs(x0.reshape(4,3)).sum(1)[:,None]).ravel()
    signs=np.array(list(itertools.product([1,-1],repeat=3)))
    def con(z): 
        W=z[:12].reshape(4,3); M=z[12:]
        try: U=dual(W)
        except Exception: return -np.ones(56)
        return np.concatenate([(1-W@signs.T).ravel(),(M[:,None]-U).ravel(),(M[:,None]+U).ravel()])
    U=dual(x0.reshape(4,3)); M=np.abs(U).max(1)
    r=minimize(lambda z:z[12:].sum(),np.concatenate([x0,M]),constraints=[{'type':'ineq','fun':con}],method='SLSQP',options=dict(maxiter=500,ftol=1e-13))
    if con(r.x).min()<-1e-7: return None
    return r.x
cnt=collections.Counter(); keep={}
perms=list(itertools.permutations(range(3))); 
def canon(W,M):
    best=None
    for p in perms:
        for s in itertools.product([1,-1],repeat=3):
            X=np.round((W[:,p]*s),3)+0.0; Y=np.hstack([np.round(M,3)[:,None],X])
            t=tuple(sorted(map(tuple,Y)))
            if best is None or t<best: best=t
    return best
for k in range(600):
    try: x=f_ext()
    except np.linalg.LinAlgError: continue
    if x is None: cnt['fail']+=1; continue
    v=x[12:].sum()
    if v>3+1e-6: cnt['local %.2f'%v]+=1; continue
    W=x[:12].reshape(4,3); c=canon(W,x[12:]); cnt['ok']+=1; keep[c]=keep.get(c,0)+1
print(cnt); print(len(keep))
for c,n in sorted(keep.items(),key=lambda t:-t[1])[:40]:
    print(n); [print('   M=%.3f  w='%r[0],r[1:]) for r in c]
