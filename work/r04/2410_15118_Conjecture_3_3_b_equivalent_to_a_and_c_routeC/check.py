import numpy as np
rng=np.random.default_rng(1)
def powm(H,a):
    w,V=np.linalg.eigh(H); w=np.clip(w,0,None); return (V*w**a)@V.conj().T
def rnd(N,cplx,kind):
    d=rng.integers(1,N+1)
    G=rng.normal(size=(N,d))+(1j*rng.normal(size=(N,d)) if cplx else 0)
    if kind==0: Q=np.linalg.qr(G)[0]; return Q@Q.conj().T          # projection
    if kind==1: return G@G.conj().T                                # Wishart
    if kind==2: H=np.eye(N)*1.0+.3*(G@G.conj().T)/d; return H      # near identity
    Q=np.linalg.qr(np.eye(N,d)+.3*G)[0]; return Q@Q.conj().T       # near coordinate projection
# 1. complex: E||Cu||_p^p >= Tr C^p, Steinhaus u (Monte Carlo), rowwise too
worst=9; wr=9
for it in range(400):
    N=int(rng.integers(2,9)); C=rnd(N,True,it%4); p=rng.uniform(1.02,1.98)
    u=np.exp(2j*np.pi*rng.random((N,40000))); Y=np.abs(C@u)**p
    m1=np.real(np.diag(C)); m2=np.sum(abs(C)**2,1); row=np.real(np.diag(powm(C,p)))
    assert np.all(row<=m1**(2-p)*m2**(p-1)*(1+1e-9))
    e=Y.mean(1); wr=min(wr,(e/(m1**(2-p)*m2**(p-1))).min()); worst=min(worst,e.sum()/row.sum())
print("complex sum ratio min",worst,"row ratio min",wr,"(MC error ~ .005)")
# 2. entropy lemma with psi, for Gaussian and few-term W
psi=lambda t: np.where(t<=1,2*t,(1+t)*np.log(np.maximum(t,1))+2)
m=9
for s in np.geomspace(.01,100,40):
    for n in (1,2,3,30):
        c=np.ones(n)*np.sqrt(s/n); W=c@np.exp(2j*np.pi*rng.random((n,40000)))
        X=1+W; Y=abs(X)**2; a=(Y*np.log(Y)).mean(); b=psi(abs(W)**2).mean(); R=2*(1+s)*np.log(1+s)
        m=min(m,R/b)
        if n==3 and s<3 and abs(a-b)>.08+.08*b: print("psi mismatch",s,a,b)
print("min 2(1+s)log(1+s)/E psi:",m)
# 3. real, p<=4/3: exact expected value of sign rounding
w=9
for it in range(20000):
    N=int(rng.integers(2,9)); A=rnd(N,False,it%4); p=rng.uniform(1.001,4/3); s=p/(2-p); q=p/(p-1)
    al=np.diag(A); a=al**((s-1)/2); G=np.clip(A/np.sqrt(np.outer(al,al)),-1,1)
    V=2/np.pi*np.sum(A*np.outer(a,a)*np.arcsin(G)); nz=np.sum(a**q)**(2/q)
    S=np.sum(np.clip(np.linalg.eigvalsh(A),0,None)**s)**(1/s); w=min(w,V/nz/S)
print("real p<=4/3 min ratio",w)
# 4. real projections, p<=pi/(pi-1)
w=9
for it in range(20000):
    N=int(rng.integers(2,9)); A=rnd(N,False,0 if it%2 else 3); q=np.pi+rng.random()*(4-np.pi); d=np.trace(A)
    al=np.diag(A); a=np.sqrt(al); G=np.clip(A/np.outer(a,a),-1,1)
    V=2/np.pi*np.sum(A*np.outer(a,a)*np.arcsin(G)); w=min(w,V/np.sum(a**q)**(2/q)/d**(1-2/q))
print("real projections min ratio",w)
