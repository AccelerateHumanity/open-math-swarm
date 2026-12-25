# numerical test of every inequality used in the proof, on random and on degenerate reversible chains
import numpy as np
r=np.random.default_rng(5); worst={}
def rec(k,v): worst[k]=min(worst.get(k,9e9),v)
import warnings; warnings.filterwarnings('ignore')
for it in range(60000):
    n=int(r.integers(2,7)); W=np.exp(r.normal(size=(n,n))*r.choice([.3,1,2,4])); M=r.random((n,n))<r.choice([0,.3,.6]); W[M]=0
    if r.random()<.6: W[0]+=0; W[0]*=r.choice([1,30,1000])
    if r.random()<.5: W[0,0]=0
    W=np.triu(W); W=W+W.T-np.diag(np.diag(W))
    if (W.sum(1)==0).any(): continue
    t=int(r.choice([1,1,1,3,5,9])); s=int(r.choice([2,2,4,6,20])); T=t+s
    d=W.sum(1); P=W/d[:,None]; pi=d/d.sum(); A=W/np.sqrt(np.outer(d,d)); Ds=[];viol=[]
    ys=np.argsort(-pi)
    for y in range(n):
        k=np.arange(n)!=y; p=pi[y]; lam,U=np.linalg.eigh(A[np.ix_(k,k)]); c=(U.T@np.sqrt(pi[k]))**2; u=abs(lam)
        S=lambda j:(c*lam**j).sum(); C=lambda j:(c*u**j).sum()
        N=(c*u**T)[lam<0].sum(); D=S(T)-S(t)*S(s); Ds.append(D)
        rec('A',(C(T-1)-C(T))/4-2*N); rec('star',D-(p*C(T)-(C(T-1)-C(T))/4)); rec('S1',C(1)-(1-2*p))
        if p<=3/8:
            rec('gain',D-p*C(T)*(1-1/(4*(1-2*p)))); rec('CT',C(T)-(1-p)*((1-2*p)/(1-p))**T)
        elif D<-1e-15:
            rec('cap',4/675*.4**(T-3)*(1-p)+D); viol.append(y)
        Q=P[np.ix_(k,k)]; h=lambda j:np.linalg.matrix_power(Q,j)@np.ones(n-1); q=pi[k]
        ht,hs=h(t),h(s); i=q.argmax(); R=np.arange(n-1)!=i; rt,rs=(q*ht)[R].sum(),(q*hs)[R].sum()
        rec('second',D+q[i]*(ht[i]*rs+hs[i]*rt)+rt*rs)
    rec('total',sum(Ds)); rec('nviol',-len(viol)); worst['violcount']=worst.get('violcount',0)+len(viol)
print(worst)
import numpy as np
mu=np.linspace(.01,.625,100001); p=np.minimum(mu,5/16)
print('case mu>=.01 margin', (mu*(1-2*p)**2*(3-8*p)/(4*(1-p)**2)-4/675*(1+mu)).min())
