"""Finite-dimensional numerical sanity checks of the three quantitative steps (not a proof)."""
import numpy as np
rng=np.random.default_rng(1)
cg=lambda *s: rng.normal(size=s)+1j*rng.normal(size=s)
ip=lambda x,y: np.vdot(y,x)          # linear in x
bad=0
for t in range(300):
    n=int(rng.integers(4,24)); s=int(rng.integers(1,n))
    T=cg(n,n)+rng.uniform(0,3)*np.eye(n)
    F=T@np.linalg.qr(cg(n,n))[0]                 # columns f_k = T b_k
    A=np.linalg.svd(T,compute_uv=False)[-1]**2   # lower frame bound
    Q=np.linalg.qr(cg(n,s))[0]                   # orthonormal basis v_j of S
    G=Q@(Q.conj().T@F)                           # g_k = P_S f_k
    # signs chosen greedily, as in lemma exists_signs
    y=np.zeros(n,complex)
    for k in range(n):
        y = y+G[:,k] if np.linalg.norm(y+G[:,k])>=np.linalg.norm(y-G[:,k]) else y-G[:,k]
    sq=(abs(G)**2).sum(); ny=np.linalg.norm(y)
    l1=sum(abs(ip(y/ny,F[:,k])) for k in range(n))  # a lower bound for C
    e=1e-8*(1+sq)
    ok = sq<=ny**2+e and ny<=l1+e and s*A<=sq+e
    # lower frame inequality on unit v in S, Bessel identity <v,g>=<v,f>
    ok &= all((abs(Q[:,j].conj()@F)**2).sum()>=A-e for j in range(s)) and np.allclose(Q.conj().T@G,Q.conj().T@F)
    bad+=not ok
print("trials 300, violations",bad)
# separation / bound for M with finitely many d_m, u_{m,n}
m,nn,s=6,5,7; W=np.linalg.qr(cg(s+m*nn,s+m*nn))[0]
D=cg(s,m); D/=np.maximum(1,np.linalg.norm(D,axis=0)); D=W[:,:s]@D
M=[D[:,i]+W[:,s+i*nn+j] for i in range(m) for j in range(nn)]
d=[np.linalg.norm(a-b) for i,a in enumerate(M) for b in M[:i]]
print("min distance",min(d),"sqrt2",2**.5,"max norm",max(map(np.linalg.norm,M)))
