import numpy as np, sys
from math import comb
sys.path.insert(0,'.')
from kz import analyse
def witt(p,n):  # W(1;n): basis x^(a) d, a=0..p^n-1; [x^(a)d, x^(b)d] = (C(a+b-1,a)-C(a+b-1,b)) x^(a+b-1) d
    N=p**n; C=np.zeros((N,N,N),dtype=np.int64)
    for a in range(N):
        for b in range(N):
            c=a+b-1
            if 0<=c<N:
                C[a,b,c]=(comb(c,a)-comb(c,b))%p
    return C
def sub(C,p,basis):
    import numpy as np
    B=np.array(basis); d=len(B); full=C.shape[0]
    # coordinates by solving via least squares mod p: use generic elimination
    from kz import rref_rank_null
    out=np.zeros((d,d,d),dtype=np.int64)
    for i in range(d):
        for j in range(d):
            v=np.einsum('a,b,abk->k',B[i],B[j],C)%p
            # solve x B = v
            A=np.concatenate([B.T,v[:,None]],axis=1)
            R,piv=rref_rank_null(A,p); assert d not in piv
            x=np.zeros(d,dtype=np.int64)
            for r,c in enumerate(piv): x[c]=R[r,d]
            out[i,j]=x
    return out
def gl(p,n,sl=False):
    E=[]
    for i in range(n):
        for j in range(n):
            M=np.zeros((n,n),dtype=np.int64); M[i,j]=1; E.append(M)
    basis=E
    def coords(M): return M.reshape(-1)%p
    d=n*n; C=np.zeros((d,d,d),dtype=np.int64)
    for a in range(d):
        for b in range(d):
            C[a,b]=coords(E[a]@E[b]-E[b]@E[a])
    return C
if __name__=="__main__":
    for p,n in [(2,1),(2,2),(2,3),(3,1),(2,4)]:
        C=witt(p,n); N=C.shape[0]
        analyse(C,p,f"W(1;{n})")
        # derived algebra W' : drop top basis element for p=2? compute derived
        D=[np.eye(N,dtype=np.int64)[k] for k in range(N-1)]
        try: analyse(sub(C,p,D),p,f"W(1;{n})' (basis without top)")
        except AssertionError as e: print("not sub",e)
    for p,n in [(2,2),(2,3),(3,2)]:
        C=gl(p,n); analyse(C,p,f"gl_{n}")
        d=n*n; eye=np.eye(d,dtype=np.int64)
        basis=[eye[i*n+j] for i in range(n) for j in range(n) if i!=j]+[eye[i*n+i]-eye[(i+1)*n+i+1] for i in range(n-1)]
        analyse(sub(C,p,basis),p,f"sl_{n}")
