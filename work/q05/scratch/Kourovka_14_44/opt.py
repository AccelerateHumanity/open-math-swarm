import sys,json,math,random,itertools
import numpy as np
from fractions import Fraction
random.seed(1)
best=[]
def exact(d,n,pi):
    def S(T,use):
        return sum(c*math.prod(p**(k*f) for p,k,f,u in zip(d['mp'],n,v,use) if u) for v,c in T)
    a=[p in pi for p in d['mp']]; b=[not x for x in a]
    return Fraction(S(d['L'],[1]*len(n)), S(d['P'],a)*S(d['Q'],b))
for fn in sys.argv[1:]:
  for line in open(fn):
    try: d=json.loads(line)
    except Exception: continue
    m=len(d['mp'])
    if m==0: continue
    lp=np.log(np.array(d['mp'],float))
    arr={}
    for k in 'LPQ':
        arr[k]=(np.array([v for v,c in d[k]],float)*lp, np.log(np.array([c for v,c in d[k]],float)))
    md=np.array(d['md'])
    ex=[p for p in set(d['mp']) if p not in d['ps']]
    for sub in itertools.product([0,1],repeat=len(ex)):
        pi=set(d['pi'])|{p for p,s in zip(ex,sub) if s}
        a=np.array([p in pi for p in d['mp']],float)
        # enumerate n with total<=T
        Ns=[]
        for t in range(0,5):
            if math.comb(m+t-1,t)>6000: 
                for _ in range(4000):
                    z=np.zeros(m); 
                    for i in random.choices(range(m),k=t): z[i]+=1
                    Ns.append(z)
            else:
                for c in itertools.combinations_with_replacement(range(m),t):
                    z=np.zeros(m)
                    for i in c: z[i]+=1
                    Ns.append(z)
        N=np.array(Ns)
        def ls(k,M):
            X=M@arr[k][0].T+arr[k][1]; mx=X.max(1,keepdims=True)
            return mx[:,0]+np.log(np.exp(X-mx).sum(1))
        r=ls('L',N)-ls('P',N*a)-ls('Q',N*(1-a))
        for j in np.argsort(-r)[:3]:
            best.append((r[j],d['name'],sorted(pi),N[j].astype(int).tolist(),d['mp'],d['md']))
            if r[j]>-1e-9:
                f=exact(d,N[j].astype(int).tolist(),pi)
                if f>=1: print("HIT",f,float(f),best[-1],flush=True)
    if len(best)>20000: best=sorted(best,key=lambda t:-t[0])[:200]
best.sort(key=lambda t:-t[0])
for b in best[:40]: print(math.exp(b[0]),*b[1:])
