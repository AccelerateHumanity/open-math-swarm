"""Cayley graphs on abelian groups, arbitrary symmetric connection set S, weights w>=0 on S.
chi_v = 1+t by LP (averaging over the group), thetabar = 1+tb by LP with equality. Maximise both ratios."""
import os; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, sys, time, itertools
from scipy.optimize import minimize, linprog
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2])
groups=[(n,) for n in range(7,41)]+[(2,)*k for k in (3,4,5,6)]+[(3,3),(3,3,3),(4,4),(5,5),(6,6),(2,2,3),(2,2,5),(2,2,2,3),(2,2,7),(3,7),(3,8),(3,9),(3,3,4)]
def table(g):
    el=np.array(list(itertools.product(*[range(m) for m in g])))
    ph=(el[:,None,:]*el[None,:,:]/np.array(g)).sum(-1); return el,np.cos(2*np.pi*ph)
tabs={g:table(g) for g in groups}
def lp(C,S,eq):
    n=len(C); c=np.zeros(n+1); c[-1]=1   # M(x)=sum a_j C[x,j] <= s, minimise s
    A=np.c_[C[S],-np.ones(len(S))]; E=np.r_[np.ones(n),0][None]
    kw=dict(A_eq=np.r_[E,A],b_eq=np.r_[1,np.zeros(len(S))]) if eq else dict(A_ub=A,b_ub=np.zeros(len(S)),A_eq=E,b_eq=[1])
    r=linprog(c,bounds=[(0,None)]*n+[(None,None)],method="highs",**kw); return -1/r.fun
best={}; t0=time.time(); cnt=0; ne=0
while time.time()-t0<T:
    g=groups[rng.integers(len(groups))]; el,C=tabs[g]; n=len(el)
    neg=(-el)%np.array(g); idx={tuple(e):i for i,e in enumerate(el)}
    orb=sorted({tuple(sorted((i,idx[tuple(neg[i])]))) for i in range(1,n)})
    if rng.random()<.5:
        # superlevel set of a random positive definite function
        a=rng.random(n)**6; a/=a.sum(); a=(a+a[[idx[tuple(e)] for e in neg]])/2; m=C@a
        thr=np.quantile(m[1:],rng.uniform(.1,.6)); O=[o for o in orb if m[o[0]]<=thr]
    else: O=[o for o in orb if rng.random()<rng.uniform(.15,.8)]
    if len(O)<2: continue
    S=[o[0] for o in O]
    try: t=lp(C,S,False); tb=lp(C,S,True)
    except Exception: continue
    if t<1.0001: continue
    cnt+=1; nonex=tb>t+1e-4; ne+=nonex
    K=np.array([C[:,list(o)].sum(1) if o[0]!=o[1] else C[:,o[0]] for o in O]).T
    for p in (2.1,2.3,2.5,2.8,3,3.5,5):
      for sign in (1,-1):
        def f(s):
            l=K@(s*s); m=np.abs(l).max()+1e-300; l=l/m
            a=np.maximum(l,0);b=np.maximum(-l,0);Ep=(a**p).sum();Em=(b**p).sum()+1e-300
            gr=K.T@(p*a**(p-1)/Ep+p*b**(p-1)/Em)/m
            return -sign*(np.log(Ep)-np.log(Em)),-sign*gr*2*s
        for _ in range(2):
            r=minimize(f,rng.random(len(O))+.02,jac=True,method="L-BFGS-B"); v=-r.fun-(p-1)*np.log(t)
            k=(p,sign,bool(nonex))
            if k not in best or v>best[k][0]: best[k]=(v,g,round(t,4),round(tb,4),len(O))
            if v>1e-6: print("HIT",k,v,g,t,tb,O,(r.x**2).tolist(),flush=True)
print(cnt,ne)
for k in sorted(best): print(k,best[k])
