# maximise Phi_k over the simplex by Baum-Eagon growth transforms; compare with family F_s
import numpy as np, itertools, sys
from scipy.optimize import minimize_scalar
def setup(s):
    S=[sum(1<<i for i in c) for c in itertools.combinations(range(7),s)]
    C=np.arange(128); sg=np.array([(-1)**bin(c).count('1') for c in C],float)
    A=np.array([[1.0 if (d&c)==0 else 0. for c in C] for d in S])
    return S,sg,A
def phi(y,k,sg,A): return ((y@A)**k)@sg
def fam(s,p,S):
    T=0b111 if s==3 else 0b1111000
    y=np.zeros(35)
    for i,d in enumerate(S):
        if d==T: y[i]=1-4*p
        elif s==3 and d&0b111==0: y[i]=p
        elif s==4 and d&0b111==0b111: y[i]=p
    return y
if __name__=="__main__":
    rng=np.random.default_rng(1)
    for s in (3,4):
        S,sg,A=setup(s)
        for k in list(range(2 if s==4 else 3,13))+[16,20,30]:
            f=lambda p:-phi(fam(s,p,S),k,sg,A)
            g=np.linspace(0.001,.249,200); p0=g[np.argmin([f(p) for p in g])]
            r=minimize_scalar(f,bounds=(max(0,p0-.002),min(.25,p0+.002)),method='bounded',options={'xatol':1e-12})
            Y=rng.dirichlet(np.ones(35)*0.3,size=400)
            for it in range(6000):
                q=Y@A; G=(q**(k-1)*sg)@A.T
                Y=Y*np.maximum(G,0); Y/=Y.sum(1,keepdims=True)
            v=phi(Y,k,sg,A); b=np.argmax(v)
            sup=[("".join(str(i+1) for i in range(7) if S[j]>>i&1),round(Y[b,j],5)) for j in range(35) if Y[b,j]>1e-5]
            print(s,k,"fam %.10f p=%.6f"%(-r.fun,r.x),"best %.10f"%v[b],"frac %.2f"%np.mean(v>v[b]-1e-8),"BEATS" if v[b]>-r.fun+1e-9 else "",sup if v[b]>-r.fun+1e-9 or k<5 else len(sup),flush=True)
