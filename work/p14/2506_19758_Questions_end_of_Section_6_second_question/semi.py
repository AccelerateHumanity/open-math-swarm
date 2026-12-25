# M = F_2 h + A (A abelian, ad h|A = C) acting on V = F_2^n via H, E_1..E_k.
# Search: v in V lying in the generalized null space of every element of M, but not in the
# M-hypercentral part of V  (i.e. v in nil(V x| M) \ Z*(V x| M)).
import numpy as np, itertools, random, sys
p=2
def null2(A):
    A=A.copy()%2; rows,cols=A.shape; piv=[]; r=0
    for c in range(cols):
        nz=np.nonzero(A[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]; A[[r,i]]=A[[i,r]]
        m=A[:,c].copy(); m[r]=0; A^=np.outer(m,A[r])
        piv.append(c); r+=1
        if r==rows: break
    free=[c for c in range(cols) if c not in piv]; out=[]
    for f in free:
        v=np.zeros(cols,dtype=np.uint8); v[f]=1
        for i,c in enumerate(piv): v[c]=A[i,f]
        out.append(v)
    return out
def mp(A,k):
    R=np.eye(A.shape[0],dtype=np.int64)
    for _ in range(k): R=(R@A)%2
    return R
def check(H,Es,n):
    gens=[H]+Es; k=len(gens)
    elems=[sum(c*g for c,g in zip(cs,gens))%2 for cs in itertools.product(range(2),repeat=k)]
    vecs=[np.array(v) for v in itertools.product(range(2),repeat=n)]
    W=[v for v in vecs[1:] if all(not ((mp(m,n)@v)%2).any() for m in elems)]
    if not W: return None
    # hypercentral part
    U={tuple([0]*n)}; ch=True
    while ch:
        ch=False
        for v in vecs:
            t=tuple(v)
            if t in U: continue
            if all(tuple((g@v)%2) in U for g in gens): U.add(t); ch=True
    bad=[v for v in W if tuple(v) not in U]
    return bad[0] if bad else None
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); iters=int(sys.argv[3])
Cs={'r2':np.array([[1]]),'F4':np.array([[0,1],[1,1]]),'J2':np.array([[1,1],[0,1]]),'I2':np.eye(2,dtype=int),'C3':np.array([[0,0,1],[1,0,0],[0,1,0]]),'F8':np.array([[0,0,1],[1,0,1],[0,1,0]])}
hits=0
for it in range(iters):
    name=random.choice(list(Cs)); C=Cs[name]; k=C.shape[0]
    H=np.array([[random.randint(0,1) for _ in range(n)] for _ in range(n)])
    if random.random()<0.5: H=np.triu(H) if random.random()<0.5 else np.diag(np.diag(H))
    # linear system in E (k n^2 unknowns): H E_i - E_i H - sum_j C[j,i] E_j = 0
    N=n*n; rows=[]
    basis=[]
    M=np.zeros((k*N,k*N),dtype=np.int64)
    for i in range(k):
        for a in range(n):
            for b in range(n):
                X=np.zeros((n,n),dtype=np.int64); X[a,b]=1
                col=i*N+a*n+b
                img=[np.zeros((n,n),dtype=np.int64) for _ in range(k)]
                img[i]=(H@X-X@H)%2
                for j in range(k):
                    if C[j,i]: img[j]=(img[j]+X)%2   # minus = plus
                M[:,col]=np.concatenate([m.reshape(-1) for m in img])
    ns=null2(M)
    if not ns: continue
    for t in range(20):
        s=np.zeros(k*N,dtype=np.int64)
        for v in ns:
            if random.random()<0.5: s^=v.astype(np.int64)
        Es=[s[i*N:(i+1)*N].reshape(n,n) for i in range(k)]
        if all(not E.any() for E in Es): continue
        if any(((Es[i]@Es[j]-Es[j]@Es[i])%2).any() for i in range(k) for j in range(i)): continue
        b=check(H,Es,n)
        if b is not None:
            hits+=1; print("HIT",name,"H",H.tolist(),"E",[E.tolist() for E in Es],"v",b.tolist(),flush=True)
            if hits>3: sys.exit()
print("done hits",hits)
