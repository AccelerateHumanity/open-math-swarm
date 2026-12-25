"""Follow-up to part 3 of proof_check.py: there l=2 came out 2.2 standard errors above the formula.
Same process, new seeds fixed in advance, 25 times as many paths; all runs are printed."""
import numpy as np
ls=np.array([.5,2.]); c=np.array([.4,.7]); ct=c.sum()
# states: A, u(.5), u(2) from the full first-step system over flags (0,.5,2)
fl=[0,.5,2.]; ix={(i,j):3*i+j for i in range(3) for j in range(3)}; M=np.zeros((9,9))
for (i,j),r in ix.items():
    for s,t in ((0,i),(1,j)):
        for q,k in ([(c[0],1),(c[1],2)] if t==0 else [(fl[t],0)]):
            M[r,r]+=q; M[r,ix[(k,j) if s==0 else (i,k)]]-=q
    if i==j==0: M[r,r]+=1
sol=np.linalg.solve(M,np.ones(9)); exact={.5:sol[ix[(1,0)]],2.:sol[ix[(2,0)]]}
def run(l0,N,rng):
    f=np.zeros((N,2)); f[:,0]=l0; T=np.zeros(N); al=np.arange(N)
    while len(al):
        x=f[al]; r=np.where(x==0,ct,x); tot=r.sum(1)+(x==0).all(1); T[al]+=rng.exponential(size=len(al))/tot
        z=rng.random(len(al))*tot; w=np.where(z<r[:,0],0,np.where(z<r.sum(1),1,2)); k=w<2; ii=al[k]; ww=w[k]
        cur=f[ii,ww]; f[ii,ww]=np.where(cur==0,rng.choice(ls,size=len(ii),p=c/ct),0); al=ii
    return T.mean(),T.var()
for l0 in (.5,2.):
    R=[run(l0,10**6,np.random.default_rng(1000+s)) for s in range(5)]
    m=np.mean([a for a,_ in R]); se=(np.mean([b for _,b in R])/(5*10**6))**.5
    print(l0,"runs",[round(float(a),4) for a,_ in R],"mean %.5f se %.5f exact %.5f z %.2f"%(m,se,exact[l0],(m-exact[l0])/se))
