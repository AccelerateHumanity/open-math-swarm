"""N3 for arbitrary T: R (rank t=|T|), Q (rank s) orthogonal, kill 1, Q supported off T, k=s+t:
 2 tr RL + tr Q(D-2A) <= 2m + k(t+1). Coordinate ascent over (R,Q), hill climbing over graphs."""
import numpy as np, random, time, sys
def arb(A,T,s,it=80,start=None):
    n=len(A);t=len(T);d=A.sum(1);c=3*n
    B1=2*(np.diag(d)-A)+c*np.eye(n);B2=np.diag(d)-2*A+c*np.eye(n)
    C=np.eye(n)-1/n
    low=np.ones(n);low[T]=0
    CQ=np.diag(low)-np.outer(low,low)/low.sum()
    VQ=np.linalg.qr(CQ@np.random.randn(n,s))[0] if s else np.zeros((n,0))
    old=1e9
    for _ in range(it):
        P1=C-VQ@VQ.T
        w,V=np.linalg.eigh(P1@B1@P1);VR=V[:,n-t:]
        # Q in range CQ, orth to VR
        W=CQ@VR
        u,sv,_=np.linalg.svd(W,full_matrices=False);u=u[:,sv>1e-9]
        P2=CQ-u@u.T
        w,V=np.linalg.eigh(P2@B2@P2);VQ=V[:,n-s:]
        if s and w[n-s]<c/3: return 9.
        val=np.trace(VR.T@B1@VR)+np.trace(VQ.T@B2@VQ)-c*(s+t)
        x=d.sum()+(s+t)*(t+1)-val
        if abs(x-old)<1e-10:break
        old=x
    return x
if __name__=="__main__":
    random.seed(int(sys.argv[1]));np.random.seed(int(sys.argv[1]))
    t0=time.time();best=9;cnt=0
    while time.time()-t0<float(sys.argv[2]):
        n=random.randint(4,15);p=random.choice([.1,.3,.5,.7,.9,.95]);A=np.triu(np.random.rand(n,n)<p,1).astype(float);A=A+A.T
        t=random.randint(0,n-2);s=random.randint(0,n-1-t)
        if s+t==0 or s>n-t-1: continue
        T=list(range(t));f=arb(A,T,s);bad=0
        while bad<80:
            B=A.copy()
            for _ in range(random.randint(1,3)):
                i,j=random.sample(range(n),2);B[i,j]=B[j,i]=1-B[i,j]
            f2=min(arb(B,T,s) for _ in range(2));cnt+=1
            if f2<=f:
                bad=0 if f2<f-1e-7 else bad+1;A=B;f=f2
            else:bad+=1
        if f<best-1e-7:best=f;print("n",n,"t",t,"s",s,f,A.astype(int).tolist() if f<-1e-7 else "",flush=True)
    print("evals",cnt,"best",best)
