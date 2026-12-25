"""Independent recheck: Schatten sums via eigenvalues of X*X, random orthonormal frames in C^6."""
import numpy as np
rng=np.random.default_rng(1)
def sp(X,p):
    w=np.linalg.eigvalsh(X.conj().T@X); w=w[w>1e-12]   # Tr|X|^p, |X| from X*X
    return (w**(p/2)).sum()
d=6; bad=0; cnt=0
for n in range(2,7):
    Z=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)); Q=np.linalg.qr(Z)[0]
    P=[np.outer(Q[:,j],Q[:,j].conj()) for j in range(n)]
    for p in (.25,.5,1,1.5,1.9,2,2.1,3,4,7.5):
        L=n*sum(sp(A,p)**(2/p) for A in P)**(p/2)
        for f in (1,2):                      # printed / roots of unity
            w=np.exp(f*1j*np.pi*np.arange(n)/n)
            R=sum(sp(sum(w[j]**k*P[j] for j in range(n)),p) for k in range(1,n+1))
            ok=np.isclose(L,n**(1+p/2)) and np.isclose(R,n*n) and (np.isclose(L,R) if p==2 else (L>R)==(p>2))
            cnt+=1; bad+=not ok
        if n==2:
            A,B=P; R=sp(A+B,p)+sp(A-B,p); L=2*(sp(A,p)**(2/p)+sp(B,p)**(2/p))**(p/2)
            ok=np.isclose(R,4) and np.isclose(L,2**(1+p/2)) and np.isclose(2**(2-p/2)*(L/2),R)
            cnt+=1; bad+=not ok
print("checks",cnt,"failures",bad)
