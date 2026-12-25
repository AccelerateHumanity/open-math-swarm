# numerical test of the three-point maximality lemma (finite A, random x in conv A)
import numpy as np, itertools
rng=np.random.default_rng(1); worst=-9; tests=0
def bary(p,x):
    M=np.vstack([np.array(p).T,np.ones(3)])
    if abs(np.linalg.det(M))<1e-9: return None
    return np.linalg.solve(M,[*x,1])
for _ in range(20000):
    n=rng.integers(3,9); A=rng.normal(size=(n,2))*rng.uniform(.1,2,size=2)
    x=rng.dirichlet(np.ones(n)*.5)@A; best=None
    for T in itertools.combinations(range(n),3):
        p=A[list(T)]; w=bary(p,x)
        if w is None or w.min()<0: continue
        q=p-x; s=q[0]@q[1]+q[1]@q[2]+q[0]@q[2]
        if best is None or s>best[0]: best=(s,p,w)
    if best is None: continue
    s,p,w=best; tests+=1
    m=min(np.linalg.norm(a+b-2*x) for a in A for b in A)
    # y = the point of conv(A) used in the proof; rho = dist(y,A) <= d(A)
    i=w.argmax(); y=2*x-p[i] if w[i]>.5 else p.sum(0)-2*x
    rho=np.linalg.norm(A-y,axis=1).min(); worst=max(worst,m-rho)
print("tests",tests,"max of min|a+b-2x| - dist(y,A) =",worst)
