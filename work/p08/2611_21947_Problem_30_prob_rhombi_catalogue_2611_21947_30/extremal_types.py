# Extremal pairs: all (w_j,a_j,m_j) with a_j in [-1,1]^3, |w_j|_1=3, a_j=sign(w_j) on supp w_j,
# sum m_j a_j=0, sum m_j w_j a_j^T=I.  Solve for every support/sign type up to symmetry.
import numpy as np, itertools, sys
from scipy.optimize import least_squares
rng=np.random.default_rng(1)
vecs=[s for s in itertools.product((-1,0,1),repeat=3) if any(s)]
G=[(p,e) for p in itertools.permutations(range(3)) for e in itertools.product((1,-1),repeat=3)]
def canon(q): return min(tuple(sorted(tuple(e[i]*s[p[i]] for i in range(3)) for s in q)) for p,e in G)
types=sorted({canon(q) for q in itertools.combinations_with_replacement(vecs,4)})
print(len(types))
I=np.eye(3)
for ty in types:
    s=np.array(ty,float); on=s!=0; k=on.sum()
    # each axis must be supported with positive total
    if not on.any(0).all() or (abs(s.sum(0))==4).any(): continue
    lb=np.r_[-.1*np.ones(k),-1.1*np.ones(12-k),np.zeros(4)]; ub=np.r_[3.1*np.ones(k),1.1*np.ones(12-k),np.ones(4)]
    def un(x):
        w=np.zeros((4,3)); w[on]=x[:k]*s[on]; a=s.copy(); a[~on]=x[k:12]; return w,a,x[12:]
    def f(x):
        w,a,m=un(x); return np.r_[m@a,((w*m[:,None]).T@a-I).ravel(),np.abs(w).sum(1)-3]
    sols=[]
    for _ in range(8):
        o=least_squares(f,lb+(ub-lb)*rng.uniform(.02,.98,len(lb)),bounds=(lb,ub),xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=80)
        if o.cost<1e-20:
            w,a,m=un(o.x)
            if (w*s)[on].min()>1e-4 and np.abs(a).max()<1+1e-6 and m.min()>1e-4 and not any(np.allclose(w,z[0],atol=1e-4) and np.allclose(m,z[2],atol=1e-4) for z in sols): sols.append((w,a,m,np.linalg.matrix_rank(o.jac,1e-6)))
    if sols:
        print('TYPE',ty,'nsol',len(sols),'ranks',[z[3] for z in sols][:5])
        for w,a,m,_ in sols[:2]: print('  w',np.round(w,3).tolist(),'a',np.round(a,3).tolist(),'m',np.round(m,3))
        sys.stdout.flush()
