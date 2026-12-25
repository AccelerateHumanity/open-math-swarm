# For each table: for each class C, support bipartite graph D->E (E in D*C); Hall <=> perfect matching.
import sys, numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching as mbm
def mulmod(A,B,p):
    s=18
    A1,A0=(A>>s).astype(float),(A&((1<<s)-1)).astype(float)
    B1,B0=(B>>s).astype(float),(B&((1<<s)-1)).astype(float)
    f=lambda X,Y: np.rint(X@Y).astype(np.int64)%p
    hi=f(A1,B1); mid=(f(A1,B0)+f(A0,B1))%p; lo=f(A0,B0)
    sh=1<<s
    def shl(x):  # x*2^18 mod p, p<2^36
        for _ in range(3): x=(x<<6)%p
        return x
    return (shl((shl(hi)+mid)%p)+lo)%p
def vm(A,b,p): # elementwise product mod p
    s=18; return ((((A*(b>>s))%p)<<s)%p + A*(b&((1<<s)-1))%p)%p
f=sys.stdin
while True:
    h=f.readline()
    if not h: break
    if not h.startswith('T '): continue
    _,name,k,p=h.split();k=int(k);p=int(p); assert p<2**36
    f.readline()
    inv=np.array(f.readline().split(),dtype=int)
    X=np.array([f.readline().split() for _ in range(k)],dtype=np.int64)
    deg=[pow(int(x),-1,p) for x in X[:,0]]
    Xi=X[:,inv]
    todo=[c for c in range(k) if (X[:,c]==0).any()]
    bad=[];nd=0;mind=k
    for c in todo:
        w=np.array([int(a)*d%p for a,d in zip(X[:,c],deg)],dtype=np.int64)[:,None]
        A=mulmod(X.T.copy(),vm(Xi,w,p),p)!=0
        if A[np.arange(k),np.arange(k)].all(): continue
        nd+=1
        m=mbm(csr_matrix(A.astype(np.int8)),perm_type='column')
        r=int((m>=0).sum())
        if r<k: bad.append((c+1,k-r))
    print(name,'k',k,'todo',len(todo),'nondiag',nd,'BAD' if bad else 'ok',bad,flush=True)
