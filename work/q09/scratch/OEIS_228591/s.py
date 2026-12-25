import numpy as np, sys
isprime=lambda k: k>1 and all(k%d for d in range(2,int(k**.5)+1))
N=int(sys.argv[1]); p=2147483629
def comp(k): return 1 if (k==2 or (k%2==1 and not isprime(k))) else 0
K=2*N+2
v=np.array([comp(k) for k in range(K+1)],dtype=np.int64)
# incremental: compute rank via full elimination for each n is costly; use leading principal minors via LU without pivoting? fallback: elimination per n with modular pivoting for sampled n
def detnz(n):
    M=np.array([[v[i+j+2] for j in range(n)] for i in range(n)],dtype=np.int64)%p
    for c in range(n):
        piv=None
        nz=np.nonzero(M[c:,c])[0]
        if len(nz)==0: return False
        r=c+nz[0]
        if r!=c: M[[c,r]]=M[[r,c]]
        inv=pow(int(M[c,c]),p-2,p)
        M[c]=M[c]*inv%p
        f=M[c+1:,c].copy()
        M[c+1:]=(M[c+1:]-np.outer(f,M[c])%p)%p
    return True
zeros=[n for n in range(1,N+1) if not detnz(n)]
print(zeros)
