# E[FS]-n for coGrassmannian (w^{-1} Grassmannian), convention max_{1<=i<=n+1} Y_i; Lindley recursion
import numpy as np, math
def run(n):
    K=n+2
    # state: hu,hv in {0,1}, R; uniform over words; correction for duplicated identity handled after
    W=np.zeros((2,2,K));W[0,0,0]=1.0
    for j in range(n):
        W2=np.zeros_like(W)
        for hu in (0,1):
            for hv in (0,1):
                for bu in (0,1):   # 1 = H
                    for bv in (0,1):
                        cu=1 if (bu==0 and hu) else 0; cv=1 if (bv==0 and hv) else 0
                        x=cu+cv-1; w=W[hu,hv]; t=W2[hu|bu,hv|bv]
                        if x==0: t+=w
                        elif x==1: t[1:]+=w[:-1]
                        else: t[:-1]+=w[1:]; t[0]+=w[0]
        W=W2/4
    R=np.arange(K)
    Eall=(W.sum((0,1))*R).sum()   # over 4^n word pairs, each prob 4^-n
    # words L^kH^{n-k} (n+1 of them) all = identity with chi=0; true measure: 2^n-n perms
    N=2.0**n; M=N-n
    # E_true = (N^2 Eall - [pairs with a duplicate word adjustments]) / M^2 ; identity-pairs contribute R from other only
    # sum over word pairs = sum_{perm pairs} mult(u)mult(v)R ; mult(id)=n+1 else 1
    # need S1 = sum_{v} R(id,v) over perms v = sum over words v of R(0,chi_v) minus n*R(id,id)=0
    W1=np.zeros((2,K));W1[0,0]=1.0
    for j in range(n):
        W2=np.zeros_like(W1)
        for hv in (0,1):
            for bv in (0,1):
                cv=1 if (bv==0 and hv) else 0; x=cv-1; w=W1[hv]; t=W2[hv|bv]
                if x==0: t+=w
                else: t[:-1]+=w[1:]; t[0]+=w[0]
        W1=W2/2
    S1=(W1.sum(0)*R).sum()*N   # sum over words v of R(id,v)
    tot=Eall*N*N; tot-= 2*n*S1   # remove extra multiplicity of identity on each side (R(id,id)=0)
    return tot/M/M
for n in (3,4,5,6,7,50,100,200,400,800,1600,3200):
    e=run(n); print(n,e,"minus sqrt(n/pi)",e-math.sqrt(n/math.pi),flush=True)
