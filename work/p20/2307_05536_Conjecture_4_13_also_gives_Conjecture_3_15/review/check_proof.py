"""Independent checks of the steps of the counting proof (not a proof by itself)."""
import itertools, math
from fractions import Fraction as Fr
import numpy as np
rng=np.random.default_rng(1)
# 1. exact parameter identities, for several K,t
for K in (1,2,16,64):
    t=1
    while not 1536*K**4*(1024*K**4*t)**5 < 2**t: t+=1
    m=1024*K**4*t; d=m*m; q,r=divmod(m**4,16); assert r==0 and q>=1
    tau=Fr(1,128*K**3*m); L2=2*m**3; N=256*K**4*m**3
    assert L2**2==4*d**3 and 2*d*K/tau==N and 6*d*N==1536*K**4*m**5
    assert t*N==4*q and d*d==16*q and 16*d*tau*K**3*L2==4*q
    assert not 16*q<=1+4*q+7*q
    print("K",K,"least t",t,"parameters ok")
assert Fr(9,8)**16<=2**4
# 2. gram average, exhaustively for d<=4 (d=4: 65536 matrices); exact mean is 2d^3-d^2
for d in (1,2,3,4):
    tot=0;good=0;n=2**(d*d)
    for bits in range(n):
        W=np.array([1 if bits>>i&1 else -1 for i in range(d*d)]).reshape(d,d)
        g=int(((W.T@W)**2).sum()); tot+=g; good+=g<=4*d**3
    assert tot==n*(2*d**3-d**2) and 2*good>=n
    print("d",d,"mean",tot/n,"bound",2*d**3,"good fraction",good/n)
# 3. ball count
for q in range(1,40):
    assert sum(math.comb(16*q,i) for i in range(q+1))<=2**(7*q)
# 4. rounding + pair inequality (before the lower bound (iii)), arrays with equal codes
tr=np.trunc; cnt=0; worst=0
for _ in range(20000):
    d=int(rng.integers(2,9)); k=int(rng.integers(1,12)); tau=10**rng.uniform(-2,1)
    v=rng.choice([-1,1],(d,d)); w=v.copy(); D=rng.random(d)<.5
    w[D]=rng.choice([-1,1],(int(D.sum()),d))
    L=max(np.linalg.norm(v,2),np.linalg.norm(w,2))
    z=rng.integers(-3,4,(d,k))*(~D)[:,None]*(rng.random((d,k))<.5)
    s=rng.choice([.05,.3,.9]); sg=np.where(z==0,rng.choice([-1,1],(d,k)),np.sign(z))
    a=tau*(z+sg*s*rng.random((d,k))); b=tau*(z+sg*s*rng.random((d,k)))
    A=w.T@a; B=v.T@b; S=tau*L
    if (tr(a/tau)!=tr(b/tau)).any() or (tr(A/S)!=tr(B/S)).any(): continue
    lhs=(((w-v).T@a)**2).sum()
    rhs=4*tau*(L*abs(A).sum()+L*abs(B).sum()+L*L*abs(a).sum()+L*L*abs(b).sum())
    assert lhs<=rhs*(1+1e-9); cnt+=1; worst=max(worst,lhs/rhs)
print("pair inequality: cases",cnt,"worst ratio",worst); assert cnt>500
# 5. assembled operator on finitely many blocks: v_j=sum_i w_ij u_i = L 2^(n+2)(u_j-T u_j)
ds=[4,9,16]; n0=sum(ds); T=np.eye(n0); o=0; info=[]
for n,d in enumerate(ds):
    w=rng.choice([-1,1],(d,d)); L=np.linalg.norm(w,2)*1.1
    T[o:o+d,o:o+d]-=w/L/2**(n+2); info.append((o,d,w,L,n)); o+=d
assert np.linalg.norm(np.eye(n0)-T,2)<=.5
for o,d,w,L,n in info:
    lhs=np.zeros((n0,d)); lhs[o:o+d]=w
    assert np.allclose(lhs,L*2**(n+2)*(np.eye(n0)-T)[:,o:o+d])
# 6. T-dual basis: <Tx,(T*)^-1 b_n>=<x,b_n>
assert np.allclose(np.linalg.inv(T)@T,np.eye(n0))
# 7. the short (Fourier) argument: max over both bases >= (A/sqrt B) d^(1/4)
mn=9
for _ in range(3000):
    d=int(rng.choice([4,16,64])); M=d+int(rng.integers(0,d))
    F=np.exp(-2j*np.pi*np.outer(range(d),range(d))/d)/d**.5
    G=rng.normal(size=(d,M))+1j*rng.normal(size=(d,M))
    if rng.random()<.5: G=np.linalg.qr(G)[0][:,:d]
    if rng.random()<.1: G=np.eye(d)
    sv=np.linalg.svd(G,compute_uv=False); A,B=sv[-1]**2,sv[0]**2
    val=max(abs(G).sum(1).max(),abs(F.conj().T@G).sum(1).max())
    rt=val/(A/B**.5*d**.25); assert rt>=1-1e-9; mn=min(mn,rt)
print("Fourier bound: min ratio",mn)
print("ALL CHECKS PASSED")
