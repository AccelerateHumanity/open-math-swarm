# Independent numerical check of the key steps (floating point; facets give exact containment tests).
import numpy as np, itertools
from scipy.spatial import ConvexHull
rng=np.random.default_rng(1)
def simplex(n):
    M=np.eye(n+1)-1/(n+1); U,S,Vt=np.linalg.svd(M); V=M@Vt[:n].T
    return V/np.linalg.norm(V,axis=1,keepdims=True)
def facets(P):
    H=ConvexHull(P).equations; return H[:,:-1],-H[:,-1]          # N.x<=c
def hK(N,V,eps): return np.maximum(1,(1+eps)*(N@V.T).max(1))     # support of K_eps, |N|=1
def ratio(P,V,eps):                                             # least r with K_eps in r*conv P
    N,c=facets(P); assert c.min()>0; return (hK(N,V,eps)/c).max()
def loewner(P,it=20000,tol=1e-9):                               # Khachiyan; image has minimal ball B
    m,d=P.shape; Q=np.c_[P,np.ones(m)].T; u=np.ones(m)/m
    for _ in range(it):
        X=Q*u@Q.T; M=np.einsum('ij,ij->j',Q,np.linalg.solve(X,Q)); j=M.argmax(); k=np.where(u>1e-12,M,np.inf).argmin()
        if M[j]-d-1<tol and d+1-M[k]<tol: break
        if M[j]-d-1>=d+1-M[k]: i=j; s=(M[j]-d-1)/((d+1)*(M[j]-1))
        else: i=k; s=max((M[k]-d-1)/((d+1)*(M[k]-1)) if M[k]>1 else -1e9,-u[k]/(1-u[k]))
        u=(1-s)*u; u[i]+=s
    c=P.T@u; S=(P.T*u)@P-np.outer(c,c); L=np.linalg.cholesky(np.linalg.inv(S)/d)
    R=(P-c)@L; return R/np.linalg.norm(R,axis=1).max(),u
for n in (3,4,5,6):
    V=simplex(n); G=V@V.T
    assert np.allclose(G,np.eye(n+1)*(1+1/n)-1/n)
    # (*) for each k<=n
    for k in range(1,n+1):
        s=V[:k].sum(0); e=-s/np.linalg.norm(s); q=V[:k]@e
        assert np.allclose(q**2,(n+1-k)/(n*k)) and (1/3+q**2 < -n*q).all()
    assert abs(ratio(V,V,.3)-n)<1e-9
    # k=n bad points exactly: simplex plus one point beyond the facet opposite v_n
    P=np.vstack([V,-(1/n+.1)*V[n]]); bad=[i for i in range(n+1) if (P@V[i]).min()>-1/n-1e-12]
    s=V[bad].sum(0); e=-s/np.linalg.norm(s)
    for eps in (0,.1,.5):
        best=[]
        for t in (.03,.01,.003,.001):
            Q=P+t*(e-np.outer(P@e,e)-P/3); assert np.linalg.norm(Q,axis=1).max()<=1+1e-12
            best.append(ratio(Q,V,eps))
        print('n',n,'bad',bad,'eps',eps,'before',round(ratio(P,V,eps),5),'after motion',np.round(best,5)); assert min(best)<n
    # random polytopes in maximal position: decomposition, B/n in C
    w=0
    for _ in range(20):
        R,u=loewner(rng.normal(size=(rng.integers(n+2,3*n+2),n)))
        assert np.abs(R.T@u).max()<1e-3 and np.abs((R.T*u)@R-np.eye(n)/n).max()<1e-3
        N,c=facets(R); w=max(w,1/c.min()); assert c.min()>1/n-1e-4
    print('  random: worst r with B in rC =',round(w,4),'<=',n)
print('all checks passed')
