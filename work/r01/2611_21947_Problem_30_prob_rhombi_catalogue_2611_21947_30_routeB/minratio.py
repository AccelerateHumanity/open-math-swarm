# upper estimates of min ratio for a simplex with vertex rows V (n+1,n); frame B=Q diag(r), Q orthogonal
import numpy as np, sys
from scipy.linalg import expm
from scipy.optimize import minimize, linprog
rng=np.random.default_rng(0)
def grads(V):
    n=V.shape[1]; return np.linalg.inv(np.hstack([V,np.ones((n+1,1))]))[:n,:].T
def solve(V,starts=30,seed=0):
    rng=np.random.default_rng(seed); n=V.shape[1]; G=grads(V)
    iu=np.triu_indices(n,1); na=len(iu[0]); best=(9e9,None)
    # vars: a(na) (skew, about base Q0), s=1/r scaled (n), q(n), M(n+1), C pos/neg split (n+1,n) t>=|w|
    # scale: outer body = q + Q diag(r) l1ball ; inner scaled by 1/ratio ; ratio=sum M, M_j=max r_i|G Q|
    for _ in range(starts):
        Q0=np.linalg.qr(rng.normal(size=(n,n)))[0]
        def unpack(z):
            A=np.zeros((n,n)); A[iu]=z[:na]; A=A-A.T; return Q0@expm(A), z[na:na+n], z[na+n:na+2*n]
        def con(z):
            Q,r,q=unpack(z); k=na+2*n; M=z[k:k+n+1]; t=z[k+n+1:].reshape(n+1,n)
            W=(V-q)@Q            # |W_ji| <= t_ji r_i, sum t<=1
            U=(G@Q)*r
            return np.concatenate([(t*r-W).ravel(),(t*r+W).ravel(),1-t.sum(1),(M[:,None]-U).ravel(),(M[:,None]+U).ravel(),r-1e-3])
        q=V.mean(0); W=(V-q)@Q0; r=np.abs(W).sum(1).max()*np.ones(n)
        U=(G@Q0)*r
        z=np.concatenate([np.zeros(na),r,q,np.abs(U).max(1),(np.abs(W)/r).ravel()])
        k=na+2*n
        res=minimize(lambda z:z[k:k+n+1].sum(),z,constraints=[{'type':'ineq','fun':con}],method='SLSQP',options=dict(maxiter=300,ftol=1e-11))
        if con(res.x).min()>-1e-7 and res.fun<best[0]:
            Q,r,q=unpack(res.x); best=(res.fun,(Q,r,q,res.x[k:k+n+1],((V-q)@Q)/r,(G@Q)*r))
    return best
def corner(n): return np.vstack([np.zeros(n),np.eye(n)])
def regular(n):
    s=(1-np.sqrt(n+1))/n; return np.vstack([s*np.ones(n),np.eye(n)])
def scheme(n): return np.tril(np.ones((n+1,n)),-1)
if __name__=="__main__":
    np.set_printoptions(precision=4,suppress=True)
    for n,st in [(2,20),(3,60),(4,40),(5,20)]:
        for name,f in [('corner',corner),('regular',regular),('orthoscheme',scheme)]:
            b=solve(f(n),st); print(n,name,b[0],flush=True)
            if b[1] and n<5: print(' M',b[1][3]);print(' W',b[1][4].tolist() if 0 else b[1][4]); print(' U',b[1][5])
