# best certificate: max over potentials x^tau (tau in TS) of sum_{i<j} min_E[ W^2 - 2 sum_tau c_tau |dx^tau| ] - g^2 + 2 sum dx^tau d(rho+tau th/2)
import numpy as np, sys, time
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def cert(X,s,TS):
    X=X-X.mean(0);Qq,_=np.linalg.qr(X);n=len(X);Q=Qq[:,:s]@Qq[:,:s].T;R=Qq[:,s:]@Qq[:,s:].T
    th=np.diag(Q);rh=np.diag(R);pi=rh+th/2
    pr=[(i,j) for i in range(n) for j in range(i)];m=len(pr);q=len(TS)
    # vars: x (q*n), z(q*m), y(m)
    N=q*n+q*m+m;c=np.zeros(N);A=[];b=[];const=0;r=0;I=[];J=[];V=[]
    def add(row,rhs):
        nonlocal r
        for (a,v) in row:I.append(r);J.append(a);V.append(v)
        b.append(rhs);r+=1
    for e,(i,j) in enumerate(pr):
        al=pi[i]+pi[j]-2*(Q+R)[i,j];const-=(pi[i]-pi[j])**2+th[i]*th[j]
        c[q*n+q*m+e]-=1
        rn=[(q*n+q*m+e,1)];re=[(q*n+q*m+e,1)]
        for u,t in enumerate(TS):
            at=rh[i]+rh[j]-2*R[i,j]+t/2*(th[i]+th[j]-2*Q[i,j]);d=rh[i]-rh[j]+t/2*(th[i]-th[j])
            c[u*n+i]-=2*d;c[u*n+j]+=2*d
            z=q*n+u*m+e
            add([(u*n+i,1),(u*n+j,-1),(z,-1)],0);add([(u*n+i,-1),(u*n+j,1),(z,-1)],0)
            rn.append((z,2*at));re.append((z,2*(2-at)))
        add(rn,al**2);add(re,(2-al)**2)
    res=linprog(c,A_ub=coo_matrix((V,(I,J)),shape=(r,N)).tocsr(),b_ub=b,bounds=[(-3,3)]*(q*n)+[(0,None)]*(q*m)+[(None,None)]*m,method='highs')
    return -res.fun+const,res.x[:q*n].reshape(q,n),rh,th
if __name__=="__main__":
  rng=np.random.default_rng(int(sys.argv[1]))
  for TS in [(1,),(0,),(2,),(0,1,2)]:
    W=(9,);T0=time.time();cnt=0
    while time.time()-T0<float(sys.argv[2]):
        n=rng.integers(3,8);k=rng.integers(1,n);t=rng.integers(0,k+1);s=k-t
        X=rng.normal(size=(n,k))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=cert(X,s,TS)[0];h=.4;cnt+=1
        for it in range(120):
            Y=X+h*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=cert(Y,s,TS)[0]
            if c<=b:X,b=Y,c
            else:h=max(h*.96,1e-3)
        if b<W[0]-1e-7:W=(b,int(n),int(s),int(t));S=(X,s)
    print(TS,cnt,W,flush=True)
    if W[0]<-1e-6:
        v,x,rh,th=cert(*S,TS);print(np.round(rh,3),np.round(th,3));print(np.round(x-x.min(1,keepdims=True),3))
