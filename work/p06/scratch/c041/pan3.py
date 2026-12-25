# two-symbol block with colours (a,b) versus beta at large n: does strict inequality for m>=7 persist?
import numpy as np, scipy.sparse.linalg as sl, sys
from math import cos,pi
from pan import beta
def two(m,n,a,b):
    # state f[p,q], p!=q (1-indexed ->0). (Af)(p,q)=sum_i 2cos(..) f(r_i(p,q))
    P,Q=np.meshgrid(np.arange(1,n+1),np.arange(1,n+1),indexing='ij'); off=(P!=Q)
    ca,cb,cab=[2*cos(2*pi*x/m) for x in (a,b,a+b)]
    def mv(v):
        f=v.reshape(n,n)*off; out=2*(np.minimum(P,Q)-1)*f
        # i in [p,q-1], p<q: (i+1-p,q): sum_{x=1}^{q-p} f(x,q)
        C=np.vstack([np.zeros((1,n)),np.cumsum(f,0)]); R=np.hstack([np.zeros((n,1)),np.cumsum(f,1)])
        d=np.clip(Q-P,0,None); out+=ca*C[d,Q-1]
        d2=np.clip(P-Q,0,None); out+=cb*R[P-1,d2]
        # i>=max: (i+1-p,i+1-q), diagonal sums; along diagonal delta=q-p, i+1-max from 1..n+1-max
        D=np.zeros((n+1,n+1)); 
        for k in range(1,n+1): D[k,1:]=f[k-1,:]; D[k,1:]+=D[k-1,:-1]
        # want sum over i of f(i+1-p,i+1-q): diag with q'-p' = p-q ; end at (n+1-p,n+1-q); starts at boundary min=1
        out+=cab*D[n+1-P,n+1-Q]
        return (out*off).ravel()
    A=sl.LinearOperator((n*n,n*n),matvec=mv,dtype=float)
    return 2*n-sl.eigsh(A,k=1,which='LA',tol=1e-8,ncv=40)[0][0]
if __name__=="__main__":
    print('check',two(7,8,1,-1),1.51751)
    for m in (7,8):
        for n in (10,30,60,100,150):
            b=beta(m,n); r={(x,y):two(m,n,x,y) for x in range(1,m//2+1) for y in ([-x] if n>10 else range(m))}
            k=min(r,key=r.get); print(m,n,'beta',round(b,6),'min pair',k,round(r[k],6),{q:round(v,5) for q,v in r.items() if (q[0]+q[1])%m==0},flush=True)
