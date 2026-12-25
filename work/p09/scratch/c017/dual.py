# (D) A,B doubly stochastic, AA^T+BB^T <= I on centred vectors, s centred, z=|s|^(p-1)sgn s, q=p/(p-1):
#     |A^T z|_q^q + |B^T z|_q^q <= |z|_q^q ?   (D) implies p-Stam by Hoelder. Matrices: mixes of m permutations.
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]))
def f(x,n,p,P1,P2):
    m=len(P1);w=x[n:n+m]**2;A=np.tensordot(w/w.sum(),P1,1);w=x[n+m:]**2;K=np.tensordot(w/w.sum(),P2,1)-1/n
    q=p/(p-1);s=x[:n]-x[:n].mean();s=s/np.abs(s).max();A0=A-1/n
    w,U=np.linalg.eigh(np.eye(n)-A0@A0.T)
    if w[0]<1e-7: return 5.
    t=min(1.,1/np.linalg.norm((U*w**-.5)@U.T@K,2));B=t*K+1/n
    z=np.abs(s)**(p-1)*np.sign(s)
    Q=lambda v:(np.abs(v)**q).sum()
    return 1-(Q(A.T@z)+Q(B.T@z))/Q(z)
for n in (3,4,5,6):
    for p in (1.02,1.1,1.3,1.6,1.9):
        b=(9,)
        for t in range(24 if n<5 else 14):
            m=min(3*n,14);P1=np.array([np.eye(n)[rng.permutation(n)] for _ in range(m)]);P2=np.array([np.eye(n)[rng.permutation(n)] for _ in range(m)])
            x=np.concatenate([rng.normal(size=n)**(3 if t%2 else 1),rng.normal(size=2*m)**(1 if t%3 else 3)])
            for _ in range(2):
                r=minimize(f,x,args=(n,p,P1,P2),method='Powell',options=dict(maxiter=8)); x=r.x
            if r.fun<b[0]: b=(r.fun,x,P1,P2)
        x=b[1]; w=x[n:n+m]**2
        print(n,p,'min %.3g'%b[0],np.round(x[:n]-x[:n].mean(),3),np.round(np.tensordot(w/w.sum(),b[2],1),2).tolist() if b[0]<-1e-7 else '',flush=True)
