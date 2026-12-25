# LP duality test: HH holds for all p/q-atomic Nakano norms iff for every positive (L1..L4;K1..K3) with sum L = sum K
# there are a>=0 (sum 1), b>=0 (sum >=1) with  sum b_j|pair_j/K_j|^r <= sum a_i|x_i/L_i|^r  for all real x,y,z and r in {p,q}.
import numpy as np
from scipy.optimize import linprog
rng=np.random.default_rng(3)
def pts(n):
    v=rng.standard_normal((n,3))*np.exp(rng.standard_normal((n,3))*1.0);return v
V=np.vstack([pts(1500),[[a,b,c] for a in range(-3,4) for b in range(-3,4) for c in range(-3,4) if (a,b,c)!=(0,0,0)]]).astype(float)
def val(L,K,rs):
    x,y,z=V.T;P=np.abs(np.c_[x,y,z,x+y+z]);D=np.abs(np.c_[x+y,y+z,z+x]);A=[]
    for r in rs:
        R=np.c_[-(P/L)**r,(D/K)**r]; A.append(R/np.abs(R).max(1)[:,None])
    A=np.vstack(A)
    s=linprog(np.r_[np.zeros(4),-np.ones(3)],A_ub=A,b_ub=np.zeros(len(A)),A_eq=[[1,1,1,1,0,0,0]],b_eq=[1],method='highs')
    return -s.fun
for rs in [(1,2),(1.2,2),(1.5,2),(1.5,1.6),(1.8,2),(1.1,1.2)]:
    w=9;W=None;rg=np.random.default_rng(11)
    for t in range(60):
        X=rg.standard_normal((3,3))*np.exp(rg.standard_normal((3,3)));S=np.array([X[0],X[1],X[2],X.sum(0),X[0]+X[1],X[1]+X[2],X[2]+X[0]])
        N=np.abs(S).sum(1)*np.exp(.1*rg.standard_normal(7)); L,K=N[:4],N[4:]; K=K*L.sum()/K.sum()
        v=val(L,K,rs)
        if v<w: w,W=v,N
    print(rs,'min over sampled norms of max sum b (want >=1): %.5f'%w,flush=True)
