# minimise the Hornich-Hlawka gap in the Nakano space with atoms of exponent p and q
import numpy as np,sys
from scipy.optimize import minimize
S=np.array([[1,0,0],[0,1,0],[0,0,1],[1,1,1],[1,1,0],[0,1,1],[1,0,1]],float)
c=np.array([1,1,1,1,-1,-1,-1.])
def run(p,q,np_,nq,rng):
    ex=np.array([p]*np_+[q]*nq); n=len(ex)
    def f(v):
        X=v.reshape(3,n); X=X
        Y=S@X; A=np.abs(Y)+1e-300; L=A.max(1)+1e-12
        lo=np.log(L)
        for _ in range(60):  # Newton in log lambda on log of modular
            m=(np.exp(ex*(np.log(A)-lo[:,None])));s=m.sum(1);d=(m*ex).sum(1)/s
            st=np.log(s)/d; lo+=st
            if np.abs(st).max()<1e-15: break
        N=np.exp(lo); T=N[:3].sum()+N[3]
        g=c@N
        m=m/m.sum(1)[:,None]; D=(m*ex/ (Y+ (Y==0)*1e300)) ; D=D/ (m*ex).sum(1)[:,None]*N[:,None]
        gr=S.T@(c[:,None]*D); gT=S[:4].T@D[:4]
        return g/T,(gr/T-g/T**2*gT).ravel()
    best=(9,None)
    for t in range(TR):
        v=rng.standard_normal(3*n)*np.exp(rng.standard_normal(3*n)*rng.choice([0,1,3]))
        r=minimize(f,v,jac=True,method='BFGS',options=dict(maxiter=400,gtol=1e-12))
        if r.fun<best[0]: best=(r.fun,r.x.reshape(3,n))
    return best
if __name__=="__main__":
    TR=int(sys.argv[1]);rng=np.random.default_rng(1)
    for p,q in [(1,2),(1,1.5),(1,1.1),(1,1.02),(1.05,1.1),(1.1,1.2),(1.1,1.3),(1.2,1.4),(1.2,1.6),(1.2,2),(1.3,2),(1.4,2),(1.5,2),(1.5,1.6),(1.7,2),(1.8,1.9),(1.9,2)]:
        o=[]
        for a,b in [(1,2),(2,1),(2,2),(3,3)]:
            g,X=run(p,q,a,b,rng);o.append('%.2e'%g)
            if g<-1e-9 and a+b==3: print(np.round(X/abs(X).max(),4).tolist())
        print(p,q,o,flush=True)
