"""For a Lie algebra L over F_p and many L-modules V (built from the adjoint module by duals,
tensor products and composition factors), test whether in V x| L the set
W = {v in V : v in the generalized null space of rho(m) for all m in L} is contained in the
L-hypercentral part U of V.  W not in U would give v in nil(V x| L) \ Z*(V x| L)."""
import numpy as np, itertools, sys
sys.path.insert(0,'.')
from kz import nullspace, rref_rank_null, check_lie
from algs import witt, sub, gl
def matpow(A,e,p):
    R=np.eye(A.shape[0],dtype=np.int64); B=A%p
    while e:
        if e&1: R=(R@B)%p
        B=(B@B)%p; e>>=1
    return R
def rank(A,p):
    if A.size==0: return 0
    return len(rref_rank_null(A,p)[1])
def span_basis(vs,p,n):
    if len(vs)==0: return np.zeros((0,n),dtype=np.int64)
    R,_=rref_rank_null(np.array(vs)%p,p); return R
def is_rep(rho,C,p):
    d=len(rho)
    for i in range(d):
        for j in range(d):
            lhs=(rho[i]@rho[j]-rho[j]@rho[i])%p
            rhs=sum(C[i,j,k]*rho[k] for k in range(d))%p
            if (lhs-rhs)%p.any() if False else ((lhs-rhs)%p).any(): return False
    return True
def test(rho,C,p,elems):
    n=rho[0].shape[0]
    rows=[]
    Wb=np.eye(n,dtype=np.int64)
    for m in elems:
        A=sum(c*r for c,r in zip(m,rho))%p
        P=matpow(A,n,p)
        if len(Wb)==0: break
        img=(P@Wb.T)%p   # n x k
        ns=nullspace(img,p)
        Wb=(ns@Wb)%p if len(ns) else np.zeros((0,n),dtype=np.int64)
    # hypercentral part
    U=np.zeros((0,n),dtype=np.int64)
    while True:
        Q=nullspace(U,p) if len(U) else np.eye(n,dtype=np.int64)
        if len(Q)==0: break
        M=np.concatenate([(Q@r)%p for r in rho])
        Un=nullspace(M,p)
        if len(Un)==len(U): break
        U=Un
    if len(Wb)==0: return len(Wb),len(U),True
    ok = rank(np.concatenate([U,Wb]) if len(U) else Wb,p)==len(U)
    return len(Wb),len(U),ok
def adjoint(C,p):
    d=C.shape[0]; return [np.transpose(C[i]).copy()%p for i in range(d)]  # rho(e_i)[k,j]=C[i,j,k]
def dual(rho,p): return [(-r.T)%p for r in rho]
def tensor(r1,r2,p):
    n1,n2=r1[0].shape[0],r2[0].shape[0]
    return [(np.kron(a,np.eye(n2,dtype=np.int64))+np.kron(np.eye(n1,dtype=np.int64),b))%p for a,b in zip(r1,r2)]
def factors(rho,p,depth=0):
    """split into a proper submodule and quotient if a cyclic submodule is proper (random vectors)"""
    n=rho[0].shape[0]; rng=np.random.default_rng(n)
    cands=[np.eye(n,dtype=np.int64)[i] for i in range(n)]+[rng.integers(0,p,n) for _ in range(20)]
    # also kernels-based: common kernel of rho, image
    for v in cands:
        if not v.any(): continue
        S=span_basis([v],p,n); q=[v]
        while True:
            new=[(r@s)%p for r in rho for s in S]
            S2=span_basis(list(S)+new,p,n)
            if len(S2)==len(S): break
            S=S2
        if 0<len(S)<n:
            sub_=restrict(rho,S,p); quo=quotient(rho,S,p)
            return factors(sub_,p)+factors(quo,p)
    return [rho]
def coords(S,piv,v,p):
    # S in rref with pivots piv; express v in basis S
    return np.array([v[c] for c in piv])%p
def restrict(rho,S,p):
    R,piv=rref_rank_null(S,p); k=len(R)
    return [np.array([coords(R,piv,(r@R[j])%p,p) for j in range(k)]).T%p for r in rho]
def quotient(rho,S,p):
    n=rho[0].shape[0]; R,piv=rref_rank_null(S,p)
    free=[c for c in range(n) if c not in piv]
    def red(v):
        v=v.copy()%p
        for i,c in enumerate(piv):
            if v[c]: v=(v-v[c]*R[i])%p
        return v
    out=[]
    for r in rho:
        M=np.zeros((len(free),len(free)),dtype=np.int64)
        for j,f in enumerate(free):
            e=np.zeros(n,dtype=np.int64); e[f]=1; w=red((r@e)%p)
            M[:,j]=[w[c] for c in free]
        out.append(M)
    return out
def run(name,C,p,maxdim=40):
    check_lie(C,p); d=C.shape[0]
    elems=[np.array(m) for m in itertools.product(range(p),repeat=d) if any(m)]
    ad=adjoint(C,p); assert is_rep(ad,C,p)
    base=[ad,dual(ad,p)]
    mods=[]
    for b in base: mods+=factors(b,p)
    simple=[]
    for m in mods:
        if not any(m2[0].shape==m[0].shape and all((a==b).all() for a,b in zip(m,m2)) for m2 in simple): simple.append(m)
    pool=list(simple)+[ad,dual(ad,p)]
    for a in list(pool):
        for b in list(pool):
            if a[0].shape[0]*b[0].shape[0]<=maxdim: pool.append(tensor(a,b,p))
    bad=0
    for V in pool:
        for W_ in [V]+ (factors(V,p) if V[0].shape[0]<=maxdim else []):
            assert is_rep(W_,C,p)
            w,u,ok=test(W_,C,p,elems)
            if not ok:
                bad+=1; print("  COUNTEREXAMPLE CANDIDATE",name,"dimV",W_[0].shape[0],"dimW",w,"dimU",u,flush=True)
                np.save(f"/root/lab/tmp/p14nil/cand_{name}_{bad}.npy",np.array(W_))
    print(name,"p",p,"modules tested",len(pool),"bad",bad,flush=True)
if __name__=="__main__":
    p=2
    algs={}
    algs['r2']=np.zeros((2,2,2),dtype=np.int64); algs['r2'][0,1,1]=1; algs['r2'][1,0,1]=1
    C=np.zeros((3,3,3),dtype=np.int64)   # F2 h + F4
    C[0,1,2]=1;C[1,0,2]=1;C[0,2,1]=1;C[0,2,2]=1;C[2,0,1]=1;C[2,0,2]=1; algs['F2xF4']=C
    algs['W12']=witt(2,2); algs['W12d']=sub(witt(2,2),2,[np.eye(4,dtype=np.int64)[k] for k in range(3)])
    algs['gl2']=gl(2,2)
    algs['W13d']=sub(witt(2,3),2,[np.eye(8,dtype=np.int64)[k] for k in range(7)])
    algs['W13']=witt(2,3)
    for k,v in algs.items(): run(k,v,p,maxdim=int(sys.argv[1]) if len(sys.argv)>1 else 30)
