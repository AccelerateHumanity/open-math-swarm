# numerical maximisation of induced density of 6-vertex graphs over m-step graphons
import numpy as np,sys,itertools,time
from math import factorial
from scipy.optimize import minimize
F={'F9':('01 02 04 05',0.1677,0),'F11':('01 03 05 15',None,0),'F19':('01 02 03 04 15',0.087381910951,0),'F20':('01 02 04 12 15',None,0),
'F23':('02 04 05 12 15',0.111621257872924,0),'F57':('01 03 04 05 14 15 45',None,0),'F67':('02 03 05 12 14 15 45',0.039089437510310693712,0),
'F43':('01 02 05 13 15 45',24/1555,1),'F22':('01 03 04 12 15',0.061731041963616,0),'F34':('01 02 03 04 12 15',0.065031104299294,0)}
pairs=list(itertools.combinations(range(6),2))
def run(name,m,T,rng):
    es,target,rec=F[name]; E={(int(e[0]),int(e[1])) for e in es.split()}
    aut=sum(all(tuple(sorted((s[a],s[b]))) in E for a,b in E) for s in itertools.permutations(range(6)))
    N=factorial(6)/aut
    idx=np.array(list(itertools.product(range(m),repeat=6)))
    iu=[(i,j) for i in range(m) for j in range(i,m)]; pos=np.zeros((m,m),int)
    for k,(i,j) in enumerate(iu): pos[i,j]=pos[j,i]=k
    pi=[pos[idx[:,a],idx[:,b]] for a,b in pairs]; ne=len(iu)
    ed=[p in E for p in pairs]
    def f(x):
        q=x[:m]; e=np.exp(q-q.max()); p=e/e.sum(); th=x[m:]; w=np.sin(th)**2
        fac=[w[pi[k]] if ed[k] else 1-w[pi[k]] for k in range(15)]
        fac+=[p[idx[:,a]] for a in range(6)]
        L=len(fac); pre=[None]*(L+1);pre[0]=np.ones(len(idx))
        for k in range(L): pre[k+1]=pre[k]*fac[k]
        S=pre[L].sum(); gw=np.zeros(ne);gp=np.zeros(m);suf=np.ones(len(idx))
        for k in range(L-1,-1,-1):
            g=pre[k]*suf
            if k<15:
                b=np.bincount(pi[k],g,ne); gw+= b if ed[k] else -b
            else: gp+=np.bincount(idx[:,k-15],g,m)
            suf=suf*fac[k]
        if rec:
            D=1-(p**6).sum(); gp=gp/D+S*6*p**5/D**2; gw=gw/D; S=S/D
        gq=p*(gp-(gp*p).sum()); gt=gw*np.sin(2*th)
        return -N*S,-N*np.concatenate([gq,gt])
    best=0;bx=None;t0=time.time();n=0
    while time.time()-t0<T:
        n+=1
        x=np.concatenate([rng.normal(0,.5,m),rng.uniform(0,np.pi/2,ne)])
        r=minimize(f,x,jac=True,method='L-BFGS-B',options=dict(maxiter=400,ftol=1e-14,gtol=1e-10))
        if -r.fun>best+1e-12: best=-r.fun;bx=r.x
    e=np.exp(bx[:m]-bx[:m].max());p=e/e.sum();W=np.sin(bx[m:])**2
    print(name,'m',m,'runs',n,'best %.12f'%best,'target',target,'BEATS' if target and best>target+1e-7 and name!='F9' else '');print('  p',np.round(p,4),{f'{i}{j}':round(float(W[k]),3) for k,(i,j) in enumerate(iu) if W[k]>1e-3},flush=True)
if __name__=="__main__":
    rng=np.random.default_rng(5)
    for m,T in [(3,8),(4,20),(5,60),(6,int(sys.argv[1]))]:
        for name in (sys.argv[2].split(',') if len(sys.argv)>2 else F): run(name,m,T,rng)
