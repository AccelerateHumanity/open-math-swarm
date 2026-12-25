# Numerical test of the matrix lemma (Step 4 of writeup.md):
# q_0 in [0,1/(1+s)]^k, q_j(j)=lambda_j(1+s) with lambda_j(1+s)>=c, q_j(l)<=eps/k, rows sum<=1,
# then z+rho*T subset conv(q_0..q_k) subset T with rho=c/8, eps=c/4, z = q_0 + M b, b=(1/(2k))1.
import numpy as np
rng=np.random.default_rng(1)
worst=1e9
for trial in range(20000):
    k=int(rng.integers(1,30)); c=rng.uniform(0.01,1); eps=c/4
    s=max(1.0,k/eps)*rng.uniform(1,3)
    lam=rng.uniform(c/(1+s),1/(1+s),k)
    q0=lam.copy()
    Q=np.zeros((k,k))
    for j in range(k):
        off=rng.uniform(0,eps/k,k)*(rng.random(k)<0.7); off[j]=0
        if rng.random()<0.5: off=np.where(off>0,eps/k,0); off[j]=0
        Q[j]=off; Q[j,j]=lam[j]*(1+s)
        if Q[j].sum()>1: Q[j]*=1/Q[j].sum(); Q[j,j]=max(Q[j,j],c)  # keep a probability-like row
    if (Q.sum(1)>1+1e-12).any() or (np.diag(Q)<c-1e-12).any(): continue
    M=(Q-q0[None,:]).T  # column j = q_j - q_0
    rho=c/8; b=np.full(k,1/(2*k))
    for pt in [b]+[b+rho*np.linalg.solve(M,np.eye(k)[j]) for j in range(k)]:
        worst=min(worst,pt.min(),1-pt.sum())
print("min slack (must be >=0):",worst)
