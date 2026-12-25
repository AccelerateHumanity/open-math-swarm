# Numerical test of the construction in Theorem A, (i)=>(ii): random polytope K in R^d, m planks, slab box B.
# For each sign vector s: LP "is there a point of K'' with s_i(y_i-v_i) > 0 for all i" versus
# LP "is v_s in the interior of conv(K'' u B)".  They must agree (v_s on the boundary <=> orthant missed).
import numpy as np, itertools
from scipy.optimize import linprog
rng=np.random.default_rng(0); agree=dis=cov=0
def margin(P,v,s):            # max over conv(P) of min_i s_i(y_i-v_i)
    k,n=P.shape
    r=linprog(np.r_[np.zeros(k),-1],A_ub=np.c_[-(s*(P-v)),np.ones(k)].T if 0 else np.c_[-(s*(P-v)).T,np.ones(n)],b_ub=np.zeros(n),A_eq=[np.r_[np.ones(k),0]],b_eq=[1],bounds=[(0,None)]*k+[(None,None)])
    return -r.fun
def support_gap(Q,v):         # max over |g|_inf<=1 of min_k g.(v-q): 0 always attainable; LP on normalised sum
    k,n=Q.shape; best=-9
    for j in range(n):
        for e in (1,-1):      # normalise g_j = e
            b=[(-1,1)]*n; b[j]=(e,e)
            r=linprog(np.r_[np.zeros(n),-1],A_ub=np.c_[Q-v,np.ones(k)],b_ub=np.zeros(k),bounds=b+[(None,None)])
            best=max(best,-r.fun)
    return best               # >=0 iff v is not interior to conv Q
for _ in range(150):
    d=rng.integers(1,4); m=rng.integers(2,4); eta=.05
    K=rng.normal(size=(rng.integers(d+1,d+5),d)); A=rng.normal(size=(m,d)); f=K@A.T
    ctr=f.min(0)+rng.uniform(.2,.8,m)*np.ptp(f,axis=0); h=rng.uniform(.05,.6,m)*np.ptp(f,axis=0); a,b=ctr-h,ctr+h
    KK=np.array([y+eta*np.array(e) for y in f for e in itertools.product([0,1],repeat=m)])
    a2,b2=a-eta,b+eta; B=np.array(list(itertools.product(*zip(a2,b2)))); Q=np.r_[KK,B]
    for s in itertools.product([1,-1],repeat=m):
        s=np.array(s); v=np.where(s>0,b2,a2); mg=margin(KK,v,s); gp=support_gap(Q,v)
        if abs(mg)<1e-7: continue
        if (mg<0)==(gp>=-1e-9): agree+=1
        else: dis+=1
        cov+=mg<0
print('agree',agree,'disagree',dis,'boundary cases',cov)
