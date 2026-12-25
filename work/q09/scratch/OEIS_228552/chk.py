import numpy as np
isprime=lambda k: k>1 and all(k%d for d in range(2,int(k**0.5)+1))
P=2147483629
N=600
isp=np.array([isprime(k) for k in range(2*N+3)],dtype=np.int64)
def detnz(n):
    i=np.arange(n)
    A=isp[i[:,None]+i[None,:]+2].copy()
    for c in range(n):
        piv=np.nonzero(A[c:,c])[0]
        if len(piv)==0: return False
        r=c+piv[0]
        if r!=c: A[[c,r]]=A[[r,c]]
        inv=pow(int(A[c,c]),P-2,P)
        f=(A[c+1:,c]*inv)%P
        A[c+1:,c:]=(A[c+1:,c:]-(f[:,None]*A[c,c:][None,:])%P)%P
    return True
bad=[n for n in range(1,N+1) if not detnz(n)]
print("zero det n:",bad)
