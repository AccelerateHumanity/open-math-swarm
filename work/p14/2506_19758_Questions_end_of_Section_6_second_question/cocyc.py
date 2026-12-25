"""Extensions V = V1 + F u with m.u = c(m) (c a 1-cocycle M -> V1).
u lies in the generalized null space of every m in M  iff  m_s c(m) = 0 for all m, where
m_s is the semisimple part of rho(m) on V1 (kernel of m_s = generalized null space).
Since rho(m) on V maps u to c(m) and V1 is stable, gen.null condition: m^k u = m^{k-1} c(m) -> 0
iff c(m) in V1_0(m).  We compute S = {c in Z^1 : c(m) in V1_0(m) for all m} and test
whether some c in S gives u outside the hypercentral part of V."""
import numpy as np, itertools, sys
sys.path.insert(0,'.')
from kz import nullspace, rref_rank_null, check_lie
from modules import adjoint, dual, tensor, factors, is_rep, matpow, test
from algs import witt, sub, gl
def proj1(A,p):
    """matrix whose kernel is the generalized null space of A: A^n"""
    return matpow(A,A.shape[0],p)
def analyse(name,C,p,rho):
    d=C.shape[0]; n=rho[0].shape[0]
    # unknown c: n x d matrix, c(e_j) = column j ; flatten index (i,j) -> i*d+j
    eqs=[]
    for a in range(d):
        for b in range(a+1,d):
            # c([e_a,e_b]) - rho_a c(e_b) + rho_b c(e_a) = 0
            E=np.zeros((n,n*d),dtype=np.int64)
            for k in range(d):
                if C[a,b,k]:
                    for i in range(n): E[i,i*d+k]+=C[a,b,k]
            for i in range(n):
                for l in range(n):
                    E[i,l*d+b]-=rho[a][i,l]; E[i,l*d+a]+=rho[b][i,l]
            eqs.append(E%p)
    for m in itertools.product(range(p),repeat=d):
        if not any(m): continue
        A=sum(c*r for c,r in zip(m,rho))%p; P=proj1(A,p)
        # P c(m) = 0 ; c(m)_l = sum_j m_j c[l,j]
        E=np.zeros((n,n*d),dtype=np.int64)
        for i in range(n):
            for l in range(n):
                if P[i,l]:
                    for j in range(d):
                        if m[j]: E[i,l*d+j]+=P[i,l]*m[j]
        eqs.append(E%p)
    S=nullspace(np.concatenate(eqs)%p,p)
    bad=0
    for s in S[:50]:
        c=s.reshape(n,d)
        # build V = V1 + F u
        R=[]
        for j in range(d):
            M=np.zeros((n+1,n+1),dtype=np.int64); M[:n,:n]=rho[j]; M[:n,n]=c[:,j]; R.append(M%p)
        assert is_rep(R,C,p)
        elems=[np.array(m) for m in itertools.product(range(p),repeat=d) if any(m)]
        w,u,ok=test(R,C,p,elems)
        if not ok: bad+=1; print("   HIT",name,"dimV1",n,flush=True); np.save(f"/root/lab/tmp/p14nil/hit_{name}_{n}.npy",np.array(R))
    return len(S),bad
def run(name,C,p,maxdim):
    check_lie(C,p); ad=adjoint(C,p)
    pool=[]
    for b in [ad,dual(ad,p)]: pool+=factors(b,p)
    base=list(pool)
    for a in base+[ad,dual(ad,p)]:
        for b in base+[ad,dual(ad,p)]:
            if a[0].shape[0]*b[0].shape[0]<=maxdim:
                T=tensor(a,b,p); pool+=[T]+factors(T,p)
    tot=0
    for V in pool:
        k,b=analyse(name,C,p,V); tot+=b
    print(name,"modules",len(pool),"hits",tot,flush=True)
if __name__=="__main__":
    from modules2 import cross, sl
    md=int(sys.argv[1])
    algs={}
    r2=np.zeros((2,2,2),dtype=np.int64); r2[0,1,1]=1; r2[1,0,1]=1; algs['r2']=(r2,2)
    C=np.zeros((3,3,3),dtype=np.int64); C[0,1,2]=1;C[1,0,2]=1;C[0,2,1]=1;C[0,2,2]=1;C[2,0,1]=1;C[2,0,2]=1; algs['F2xF4']=(C,2)
    algs['cross']=(cross(2),2); algs['gl2']=(gl(2,2),2); algs['W12']=(witt(2,2),2)
    algs['sl2F3']=(sl(3,2),3); algs['gl2F3']=(gl(3,2),3); algs['W11F3']=(witt(3,1),3)
    algs['W13d']=(sub(witt(2,3),2,[np.eye(8,dtype=np.int64)[k] for k in range(7)]),2)
    algs['sl3']=(sl(2,3),2)
    for k,(C,p) in algs.items(): run(k,C,p,md)
