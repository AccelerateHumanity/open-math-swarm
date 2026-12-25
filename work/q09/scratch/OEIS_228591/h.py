import numpy as np, sys
M=int(sys.argv[1]); p=2147483629
L=2*(2*M+5)+10
sieve=np.ones(L,bool); sieve[:2]=False
for i in range(2,int(L**.5)+1):
    if sieve[i]: sieve[i*i::i]=False
def h(k): return 0 if sieve[2*k+1] else 1
res={}
for shift,name in ((1,'even'),(2,'odd')):
    H=np.array([[h(i+j+shift) for j in range(M)] for i in range(M)],dtype=np.int64)
    A=H.copy()
    # leading minors: elimination with no pivoting; zero pivot -> minor zero; report
    zero=[]
    k0=8
    # handle first k0 by explicit small dets (with pivoting) -> just use Schur complement
    from fractions import Fraction
    B=A[:k0,:k0]
    # modular inverse of B by Gauss-Jordan
    aug=np.concatenate([B%p,np.eye(k0,dtype=np.int64)],axis=1)
    for c in range(k0):
        r=c+np.nonzero(aug[c:,c])[0][0]
        aug[[c,r]]=aug[[r,c]]
        aug[c]=aug[c]*pow(int(aug[c,c]),p-2,p)%p
        for rr in range(k0):
            if rr!=c and aug[rr,c]:
                aug[rr]=(aug[rr]-aug[rr,c]*aug[c])%p
    Binv=aug[:,k0:]
    def mm(X,Y):
        # modular matmul with splitting to avoid overflow
        X=X%p; Y=Y%p
        lo=Y&0xFFFF; hi=Y>>16
        r1=np.zeros((X.shape[0],Y.shape[1]),dtype=np.int64)
        r2=np.zeros_like(r1)
        for t in range(X.shape[1]):
            r1=(r1+np.outer(X[:,t],lo[t]))%p
            r2=(r2+np.outer(X[:,t],hi[t]))%p
        return (r1+(r2*65536)%p)%p
    S=(A[k0:,k0:]-mm(A[k0:,:k0],mm(Binv,A[:k0,k0:])))%p
    n=S.shape[0]
    for c in range(n):
        if S[c,c]==0:
            zero.append(k0+c+1)
            print(name,'zero pivot at m=',k0+c+1,flush=True); break
        inv=pow(int(S[c,c]),p-2,p)
        f=S[c+1:,c]*inv%p
        S[c+1:,c:]=(S[c+1:,c:]-np.outer(f,S[c,c:])%p)%p
    print(name,'checked m up to',M,'zeros',zero,flush=True)
