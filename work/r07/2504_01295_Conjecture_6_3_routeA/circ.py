# circulant graphs C_n(S): nonneg LP value (chi_v) vs signed LP value (theta-bar)
import numpy as np,itertools,math
from scipy.optimize import linprog
res=[]
def lp(E,sg):
    m=E.shape[1] # E[k,s], maximize lambda_0 s.t. lambda_k>=-1
    r=linprog(-E[0],A_ub=-E,b_ub=np.ones(len(E)),bounds=[(None if sg else 0,None)]*m,method='highs')
    return -r.fun,r.x
for n in range(5,24):
    seen=set(); H=n//2; ks=np.arange(H+1)
    for r in range(2,H+1):
        for S in itertools.combinations(range(1,H+1),r):
            key=min(tuple(sorted(min(a*s%n,-a*s%n) for s in S)) for a in range(1,n) if math.gcd(a,n)==1)
            if key in seen: continue
            seen.add(key)
            E=np.array([[ (1 if 2*s==n else 2)*np.cos(2*np.pi*k*s/n) for s in S] for k in ks])
            a,x=lp(E,0); b,y=lp(E,1)
            if b>a+1e-6: res.append((math.log(b/a),n,S,a,b,y))
    R=sorted(res,key=lambda z:-z[0])
    print(n,len(res),[ (round(q[0],5),q[1],q[2],round(q[3],4),round(q[4],4)) for q in R[:3]],flush=True)
import pickle; pickle.dump(sorted(res,key=lambda z:-z[0]),open('/root/lab/tmp/circ.pkl','wb'))
