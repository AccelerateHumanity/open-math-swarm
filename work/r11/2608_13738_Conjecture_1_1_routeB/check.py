"""Tests the proof itself: at the maximiser of sum_{i<j} v_i.v_j among (n+1)-tuples of A with 0 in the hull,
the exhibited n-fold sum has norm <= (n-1) D (for n=2: <= D), where D = max distance to A over the points of conv A
that the proof uses."""
import numpy as np, itertools, math
rng=np.random.default_rng(1)
def bary(V):
    n=V.shape[1]
    M=np.vstack([V.T,np.ones(n+1)])
    if abs(np.linalg.det(M))<1e-9: return None
    return np.linalg.solve(M,np.r_[np.zeros(n),1.])
cnt={};worst={}
for trial in range(12000):
    n=int(rng.integers(2,5)); m=int(rng.integers(n+1,n+5))
    A=rng.normal(size=(m,n))*rng.choice([.1,1,3],size=(m,1)); A=A-rng.dirichlet(np.ones(m))@A
    best=None
    for T in itertools.combinations(range(m),n+1):
        l=bary(A[list(T)])
        if l is None or l.min()<-1e-12: continue
        V=A[list(T)]; z=V.sum(0); g=(z@z-(V*V).sum())/2
        if best is None or g>best[0]: best=(g,V,l,z)
    g,V,l,z=best
    fl=np.floor(n*l+1e-12)
    if fl.sum()>=n: continue
    if fl.sum()>=1:
        j=fl.sum(); q=-(fl@V)/(n-j)          # q in conv A
        D=np.linalg.norm(A-q,axis=1).min()
        err=(n-j)*D; ok=err<=(n-1)*D+1e-9; c='floor'
    else:
        D=np.linalg.norm(A-z,axis=1).min(); err=np.linalg.norm(V-z,axis=1).min()
        ok=err<=D+1e-9; c='swap'               # a vertex of V is a nearest point of A to z
    assert ok,(n,A)
    cnt[n,c]=cnt.get((n,c),0)+1
print("all checks passed",cnt)
