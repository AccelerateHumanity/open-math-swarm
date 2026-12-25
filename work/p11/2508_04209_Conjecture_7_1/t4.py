# maximize sum_{i<j} (t_ij)_+ , t=(p_i+p_j)/2-2P_ij-1 over rank-k projections P with P1=0; compare k/2
import numpy as np, sys, time
rng=np.random.default_rng(int(sys.argv[1])); T=time.time(); worst=-9
def proj(X):
    X=X-X.mean(0); Q,_=np.linalg.qr(X); return Q
def f(U):
    P=U@U.T; p=np.diag(P); t=(p[:,None]+p[None,:])/2-2*P-1; np.fill_diagonal(t,-1)
    return np.maximum(t,0).sum()/2, t
while time.time()-T<float(sys.argv[2]):
    n=int(rng.integers(3,22)); k=int(rng.integers(1,min(n,8)))
    U=proj(rng.standard_normal((n,k))*(rng.random((n,1))**3))
    v,t=f(U); step=0.05
    for it in range(3000):
        # gradient of sum over positive pairs: G = graph of t>0 ; d/dP of sum_E t = (D_G/2) - 2 A_G  (as matrix M)
        Gm=(t>0).astype(float); dg=Gm.sum(0); M=np.diag(dg)/2-Gm
        # maximize tr(U^T M U): move U toward top eigvecs of C M C
        Z=U+step*(M@U); Z=proj(Z); v2,t2=f(Z)
        if v2>=v-1e-12: U,v,t=Z,v2,t2
        else: step*=0.7
        if step<1e-6: break
    r=v-k/2
    if r>worst: worst=r; print(r,n,k,flush=True)
print('worst excess',worst)
