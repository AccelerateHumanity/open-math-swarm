"""Independent recheck (PROOF review): the bordering step and the limit construction."""
import numpy as np
from fractions import Fraction as F
from math import isqrt
rng=np.random.default_rng(1)
# 1. bordering bound on random symmetric contractions: |U'|^2 <= 1-(1-c)/4, v_k^2=D_kk/4
worst=9
for _ in range(20000):
    n=rng.integers(1,8);A=rng.normal(size=(n,n));A=A+A.T;A*=rng.uniform(.01,.99999)/np.linalg.norm(A,2)
    k=rng.integers(n);D=np.eye(n)-A@A;v=D[k]/(2*np.sqrt(D[k,k]))
    B=np.block([[A,v[:,None]],[v[None,:],np.zeros((1,1))]])
    c=np.linalg.norm(A,2)**2
    worst=min(worst,1-(1-c)/4-np.linalg.norm(B,2)**2); assert abs(v[k]**2-D[k,k]/4)<1e-12
print("random bordering: min of (bound - norm^2) =",worst); assert worst>-1e-12
# 2. exact rational run (r is a rational number slightly above sqrt(D_kk))
def posdef(M):
    M=[r[:] for r in M];n=len(M)
    for i in range(n):
        if M[i][i]<=0:return False
        for j in range(i+1,n):
            q=M[j][i]/M[i][i]
            if q: 
                for l in range(i,n):M[j][l]-=q*M[i][l]
    return True
def defect(h,d,N):
    U=[[h[i+j]*d[i]*d[j] for j in range(N)] for i in range(N)]
    return U,[[F(i==j)-sum(U[l][i]*U[l][j] for l in range(N)) for j in range(N)] for i in range(N)]
h=[F(0)]*3;d=[F(1)];N=1
for k in [0,0,1]:
    U,D=defect(h,d,N);assert posdef(D)
    r=F(isqrt(int(D[k][k]*10**12))+1,10**6);assert r*r>=D[k][k]
    v=[D[j][k]/(2*r) for j in range(N)];M=2*N;s=F(1)
    while True:
        h2=h[:M]+[v[j]/d[j] for j in range(N)]+[F(0)]*(2*M+2-M-N);d2=d+[s]*(M-N)+[F(1)]
        U2,D2=defect(h2,d2,M+1)
        assert all(U2[i][j]==U[i][j] for i in range(N) for j in range(N)) and all(U2[M][j]==v[j] for j in range(N))
        if posdef(D2):break
        s/=2
    assert D2[k][k]<=D[k][k]-v[k]**2
    print("exact: N",N,"->",M+1,"k",k,"s",s,"D_kk",float(D[k][k]),"->",float(D2[k][k]))
    h,d,N=h2,d2,M+1
# 3. floating run; orthonormality defect; the first column must fail to lie in D(W) in the limit
h=np.zeros(3);d=np.ones(1);N=1
for k in [0,0,1,0,1,2,0,1]:
    idx=np.add.outer(np.arange(N),np.arange(N));U=h[idx]*np.outer(d,d);D=np.eye(N)-U@U
    v=D[k]/(2*np.sqrt(D[k,k]));M=2*N;s=1.
    while 1:
        h2=np.concatenate([h[:M],v/d,np.zeros(M+2-N)]);d2=np.concatenate([d,s*np.ones(M-N),[1.]]);n=M+1
        U2=h2[np.add.outer(np.arange(n),np.arange(n))]*np.outer(d2,d2)
        if np.linalg.norm(U2,2)<1-1e-9:break
        s/=2
    D2=np.eye(n)-U2@U2;assert D2[k,k]<=.75*D[k,k]+1e-12
    lam=d2[:-1]/d2[1:]
    rel=np.abs(lam[:,None]*U2[1:,:-1]-(lam[:,None]*U2[1:,:-1]).T).max()/max(1,np.abs(lam).max())
    print("float: N",n,"k",k,"s %.3g"%s,"D_00..22",np.round(np.diag(D2)[:3],4),"max offdiag(3x3) %.3f"%np.abs(D2[:3,:3]-np.diag(np.diag(D2)[:3])).max() if n>2 else "","relation err %.1e"%rel,"sum lam^2 U_j0^2 %.3g"%((lam*U2[:-1,0])**2).sum())
    h,d,N=h2,d2,n
