"""Numerical checks of every lemma in writeup.md (floating point; sanity checks, not part of the proof)."""
import numpy as np
rng=np.random.default_rng(1)
def pw(C,a):
    w,U=np.linalg.eigh(C); w=np.maximum(w,1e-300); return (U*w**a)@U.conj().T
def rand(N,cx,kind):
    d=rng.integers(1,N+1)
    if kind==0: G=rng.normal(size=(N,d))+(1j*rng.normal(size=(N,d)) if cx else 0); A=G@G.conj().T
    elif kind==1:
        G=np.eye(N)+rng.choice([.05,.2,.6])*(rng.normal(size=(N,N))+(1j*rng.normal(size=(N,N)) if cx else 0)); A=G@G.conj().T
    elif kind==2:
        G=rng.normal(size=(N,N)); Q=np.linalg.qr(G)[0]; A=(Q*np.exp(4*rng.normal(size=N)))@Q.T
    elif kind==3: A=np.eye(N)-np.ones((N,N))/N
    else:
        G=np.eye(N)+.2*rng.normal(size=(N,N)); Q=np.linalg.qr(G)[0]; l=(np.arange(N)<d)+1e-9; A=(Q*l)@Q.T
    return A/np.trace(A).real
# (1) scalar function k(u)=((u+1)log u-2(u-1))/u^2
u=np.exp(np.linspace(0,15,200001)); e=((u+1)*np.log(u)-2*(u-1))/u**2; print("max kappa",e.max(),"at",u[e.argmax()])
# (2) phase lemma: E Y log Y <= -log c
worst=9
for _ in range(400):
    n=rng.integers(2,9); b=np.abs(rng.normal(size=n))**rng.choice([.3,1,3]); b[0]*=rng.choice([1,3,10]); b/=np.linalg.norm(b)
    Y=np.abs(np.exp(2j*np.pi*rng.random((40000,n)))@b)**2
    worst=min(worst,-np.log(b[0]**2)-np.mean(Y*np.log(Y+1e-300)))
print("phase lemma: min slack (Monte Carlo)",worst)
# (3) operator version
worst=9
for t in range(400):
    N=rng.integers(2,8); r=rand(N,t%2,t%5); w=np.linalg.eigvalsh(r); w=w[w>1e-14]
    z=np.exp(2j*np.pi*rng.random((40000,N)))@pw(r,.5).T
    a=np.abs(z)**2; worst=min(worst,(w*np.log(w)).sum()-np.mean((a*np.log(a+1e-300)).sum(1)))
print("entropy inequality Tr r log r - E sum|z|^2log|z|^2: min",worst)
# (4) real sign inequalities, exact arcsine covariance
def dd(v):return np.diag(v)
wa=wb=9
for t in range(20000):
    N=rng.integers(2,9); A=rand(N,0,t%5)*N; a=np.diag(A); R=np.clip(A/np.sqrt(np.outer(a,a)),-1,1); np.fill_diagonal(R,1)
    s=rng.uniform(1,2); q=2*s/(s-1); wv=a**((s-1)/2)
    val=(A*(2/np.pi)*np.arcsin(R)*np.outer(wv,wv)).sum()/(a**s).sum()**(2/q)
    ev=np.maximum(np.linalg.eigvalsh(A),0); wa=min(wa,val/(ev**s).sum()**(1/s))
    al=rng.uniform(np.pi/2-1,1); s=1+1/al; C=A; c=a; Aa=pw(np.array(C),al)
    val=(Aa*(2/np.pi)*np.arcsin(R)*np.sqrt(np.outer(c,c))).sum()/(c**(1+al)).sum()**(1/(1+al))
    wb=min(wb,val/(ev**(1+al)).sum()**(1/s))
print("sign rounding ratio, p<=4/3:",wa," 4/3<=p<=pi/(pi-1):",wb)
