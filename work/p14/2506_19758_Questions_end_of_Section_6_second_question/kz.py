"""Given structure constants of a Lie algebra over F_p, compute
K = {x : ad(y)^d x = 0 for all y in L} (exhaustively over all y) and the hypercentre Z*(L).
Since Z* <= nil <= K, K = Z* settles nil(L) = Z*(L) for that algebra."""
import numpy as np, itertools, sys
def rref_rank_null(A,p):
    A=A.copy()%p; r=0; rows,cols=A.shape; piv=[]
    for c in range(cols):
        nz=[i for i in range(r,rows) if A[i,c]]
        if not nz: continue
        i=nz[0]; A[[r,i]]=A[[i,r]]; A[r]=(A[r]*pow(int(A[r,c]),p-2,p))%p
        for k in range(rows):
            if k!=r and A[k,c]: A[k]=(A[k]-A[k,c]*A[r])%p
        piv.append(c); r+=1
        if r==rows: break
    return A[:r],piv
def nullspace(A,p):
    R,piv=rref_rank_null(A,p); n=A.shape[1]; free=[c for c in range(n) if c not in piv]; out=[]
    for f in free:
        v=np.zeros(n,dtype=np.int64); v[f]=1
        for i,c in enumerate(piv): v[c]=(-R[i,f])%p
        out.append(v)
    return np.array(out,dtype=np.int64).reshape(len(out),n)
def check_lie(C,p):
    d=C.shape[0]
    assert np.all((C+C.transpose(1,0,2))%p==0) and np.all(np.einsum('iik->ik',C)%p==0)
    # Jacobi
    J=np.einsum('jkl,ilm->ijkm',C,C)+np.einsum('kil,jlm->ijkm',C,C)+np.einsum('ijl,klm->ijkm',C,C)
    assert np.all(J%p==0),"Jacobi fails"
def analyse(C,p,name=""):
    check_lie(C,p); d=C.shape[0]
    ad=np.transpose(C,(0,2,1))  # ad[i][k][j] = coeff of e_k in [e_i,e_j]
    Ys=np.array(list(itertools.product(range(p),repeat=d)),dtype=np.int64)
    Krows=np.zeros((0,d),dtype=np.int64); Kbasis=np.eye(d,dtype=np.int64)
    for s in range(0,len(Ys),4096):
        Y=Ys[s:s+4096]; A=np.einsum('bi,ikj->bkj',Y,ad)%p
        P=np.broadcast_to(np.eye(d,dtype=np.int64),A.shape).copy(); B=A.copy(); e=d
        while e:
            if e&1: P=np.einsum('bij,bjk->bik',P,B)%p
            B=np.einsum('bij,bjk->bik',B,B)%p; e>>=1
        if len(Kbasis)==0: break
        img=np.einsum('bij,kj->bki',P,Kbasis)%p  # images of K-basis
        M=img.transpose(1,0,2).reshape(len(Kbasis),-1).T  # columns = coefficients over Kbasis
        ns=nullspace(M,p)
        Kbasis=(ns@Kbasis)%p if len(ns) else np.zeros((0,d),dtype=np.int64)
    # hypercentre: Z_{i+1} = {x : [e_j,x] in Z_i for all j}
    Z=np.zeros((0,d),dtype=np.int64)
    while True:
        # x in Z_{i+1} iff ad(e_j) x in span Z for all j: solve via quotient
        if len(Z): Q=nullspace(Z,p)   # functionals vanishing on Z: rows q with q.z=0
        else: Q=np.eye(d,dtype=np.int64)
        M=np.concatenate([(Q@ad[j])%p for j in range(d)]) if len(Q) else np.zeros((0,d),dtype=np.int64)
        Zn=nullspace(M,p) if len(M) else np.eye(d,dtype=np.int64)
        if len(Zn)==len(Z): break
        Z=Zn
    print(f"{name}: p={p} dim={d} dimK={len(Kbasis)} dimZ*={len(Z)}",flush=True)
    return Kbasis,Z
