"""Numerical check of Lemma 1: corner X=RV (R=R*) => equal compressions."""
import numpy as np
rng=np.random.default_rng(1)
def g(m,n): return rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))
for n in (1,2,5,9):
    b1,b2=[np.diag(rng.normal(size=n)) for _ in range(2)]
    c1,c2=[(lambda z:z+z.conj().T)(g(n,n)) for _ in range(2)]
    X=g(n,n); u,s,v=np.linalg.svd(X); V=u@v; R=u@np.diag(s)@u.conj().T
    A=np.block([[b1+1j*c1,1j*X],[1j*X.conj().T,b2+1j*c2]])
    I=np.eye(n)
    J=np.vstack([I, 1j*V.conj().T])/2**.5   # J : K -> S
    Jp=np.vstack([I,-1j*V.conj().T])/2**.5  # J': K -> S^perp
    print(n,abs(X-R@V).max()<1e-9,abs(J.conj().T@Jp).max(),abs(J.conj().T@A@J-Jp.conj().T@A@Jp).max())
