# Heuristic search for violations of the averaged extension lemma with loads r(A)+r(F)-r(A u F) over FLATS of a general matroid.
# adversary: rows e in B have beta-bounded mu_e ; weights lam on flats ; checks max sum_e [min_z E phi(after)] - beta*|B|*phi(1) - a*phi(1) > 0 ?
import sys, itertools, random, numpy as np
from scipy.optimize import linprog
def matroid(n,r,nonbases):
    N=1<<n; nb=set(nonbases); bases=[sum(1<<i for i in c) for c in itertools.combinations(range(n),r)]
    bases=[b for b in bases if b not in nb]
    return [max(bin(b&m).count('1') for b in bases) for m in range(N)]
def setup(n,rk):
    N=1<<n; cl=[m|sum(1<<i for i in range(n) if rk[m|1<<i]==rk[m]) for m in range(N)]
    fl=sorted({c for c in cl},key=lambda m:(rk[m],m)); return cl,fl
def run(n,rk,trials,rng):
    cl,fl=setup(n,rk); K=len(fl); full=(1<<n)-1; ix={f:i for i,f in enumerate(fl)}
    L=np.array([[rk[A]+rk[F]-rk[A|F] for F in fl] for A in fl],float) # state x constraint
    rF=np.array([rk[F] for F in fl],float)
    best=-1;R=rk[full];rec=None
    for _ in range(trials):
        beta=rng.choice([.1,.25,.4,.5,.6,.75,.9]); a=1-beta
        while True:
            B=rng.sample(range(n),R)
            if rk[sum(1<<b for b in B)]==R: break
        plus={e:np.array([ix[cl[A|1<<e]] for A in fl]) for e in B}; feas={e:np.array([not A>>e&1 for A in fl]) for e in B}
        k=rng.choice([1,2,3,4]); lam=np.zeros(K)
        for i in rng.sample(range(1,K),k): lam[i]=rng.randint(1,3)
        lam/=lam@rF; nu={e:rng.choice([0,.2,.4,.7,1])*lam.max() for e in B}; val=-9
        for it in range(12):
            phi=L@lam; mus={}
            tot=0
            for e in B: # max_mu E[ phi + min(nu, d) feas / nu infeasible ] - nu(1-a)
                g=np.where(feas[e],np.minimum(phi+nu[e],phi[plus[e]]),phi+nu[e])
                s=linprog(-g,A_ub=L.T,b_ub=beta*rF,A_eq=np.ones((1,K)),b_eq=[1],bounds=(0,None),method='highs')
                mus[e]=np.maximum(s.x,0); tot+=-s.fun-nu[e]*(1-a)-beta
            tot-=a
            # fix mu: LP over lam>=0 normalised, nu_e, h_{e,A} <= nu, <= d (A feasible)
            nv=K+len(B)*(1+K); c=np.zeros(nv); rows=[];b=[]
            from scipy.sparse import lil_matrix
            Aub=lil_matrix((2*len(B)*K,nv)); r=0
            for j,e in enumerate(B):
                o=K+j*(1+K); c[:K]-=mus[e]@L; c[o]+=1-a
                for A in range(K):
                    c[o+1+A]-=mus[e][A]
                    Aub[r,o+1+A]=1;Aub[r,o]=-1;r+=1
                    if feas[e][A]:
                        d=L[plus[e][A]]-L[A]
                        Aub[r,o+1+A]=1
                        for q in np.nonzero(d)[0]: Aub[r,q]=-d[q]
                        r+=1
            Aeq=np.zeros((1,nv));Aeq[0,:K]=rF
            s=linprog(c,A_ub=Aub.tocsr()[:r],b_ub=np.zeros(r),A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*K+[(None,None)]*(nv-K),method='highs')
            if s.x is None: break
            new=-s.fun-beta*len(B)-a
            lam=np.maximum(s.x[:K],0); nu={e:s.x[K+j*(1+K)] for j,e in enumerate(B)}
            if new<val+1e-7: break
            val=new
        if val>best: best=val; rec=(beta,B,{bin(fl[i])[2:].zfill(n):round(lam[i],3) for i in range(K) if lam[i]>1e-6},{e:{bin(fl[i])[2:].zfill(n):round(m[i],3) for i in range(K) if m[i]>1e-6} for e,m in mus.items()})
    return best,rec
if __name__=="__main__":
    rng=random.Random(int(sys.argv[2])); T=int(sys.argv[3]); w=sys.argv[1]
    f=lambda *x:sum(1<<i for i in x)
    M={'U24':(4,2,[]),'U34':(4,3,[]),'U35':(5,3,[]),'U36':(6,3,[]),'U46':(6,4,[]),'K4':(6,3,[f(0,1,2),f(0,3,4),f(1,3,5),f(2,4,5)]),
     'fano':(7,3,[f(i,(i+1)%7,(i+3)%7) for i in range(7)]),
     'vamos':(8,4,[f(0,1,2,3),f(0,1,4,5),f(0,1,6,7),f(2,3,4,5),f(2,3,6,7)])}[w]
    rk=matroid(*M); b,rec=run(M[0],rk,T,rng); print(w,b,rec)
