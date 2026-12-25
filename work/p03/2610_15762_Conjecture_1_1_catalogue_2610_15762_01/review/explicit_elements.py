"""Random test of the explicit pair b, b' of the 'if' part, for n=4,5,6 and p>=n (where irreducible cases exist)."""
import numpy as np
rng=np.random.default_rng(7); done=0
def val(x,p,l):
    v=0
    while v<l and x%p**(v+1)==0: v+=1
    return v
def det_mod(A,p):
    A=[[int(x)%p for x in r] for r in A]; n=len(A)
    for c in range(n):
        r=next((r for r in range(c,n) if A[r][c]),None)
        if r is None: return 0
        A[c],A[r]=A[r],A[c]; iv=pow(A[c][c],-1,p)
        for r in range(c+1,n):
            f=A[r][c]*iv; A[r]=[(x-f*y)%p for x,y in zip(A[r],A[c])]
    return 1
for n,p,l in [(4,5,2),(4,5,3),(5,5,2),(5,7,3),(6,7,2),(6,7,4)]:
    q=p**l
    for _ in range(3000):
        g=rng.integers(0,q,(n,n)); e=rng.integers(0,l+1,(n,n)) if rng.random()<.5 else np.full((n,n),rng.integers(0,l))
        for i in range(n):
            for j in range(i): g[i,j]=g[i,j]*p**int(e[i,j])%q
        if not det_mod(g,p) or not np.tril(g,-1).any(): continue
        v={(i,j):val(int(g[i,j]),p,l) for i in range(n) for j in range(i)}
        m=min(v.values()); i,j=max((k for k in v if v[k]==m),key=lambda k:k[0]-k[1])
        u=int(g[i,j])//p**m; c=int(rng.integers(1,p)); t=p**(l-1-m)*pow(u,-1,q)*c%q
        E=np.zeros((n,n),int); E[j,i]=1; I=np.eye(n,dtype=int)
        b=(I+t*(g@E))%q; b2=(I+t*(E@g))%q
        assert ((b@g-g@b2)%q==0).all() and not np.tril(b,-1).any() and not np.tril(b2,-1).any()
        w=(1+p**(l-1)*c)%q
        assert all(b[k,k]==(w if k==i else 1) and b2[k,k]==(w if k==j else 1) for k in range(n)); done+=1
print("explicit pairs verified:",done)
