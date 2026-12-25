import sys,json,math,itertools
import numpy as np
from fractions import Fraction
R=int(sys.argv[1]); files=sys.argv[2:]
grid1=np.arange(0,R+1)
def exact(d,n,pi):
    def S(T,use):
        return sum(c*math.prod(p**(k*f) for p,k,f,u in zip(d['mp'],n,v,use) if u) for v,c in T)
    a=[p in pi for p in d['mp']]; b=[not x for x in a]
    return Fraction(S(d['L'],[1]*len(n)), S(d['P'],a)*S(d['Q'],b))
best=[]; nrec=0
for fn in files:
  for line in open(fn):
    try: d=json.loads(line)
    except Exception: print("BADLINE",fn); continue
    nrec+=1
    m=len(d['mp'])
    if m==0: continue
    lp=np.log(np.array(d['mp'],float))
    arr={k:(np.array([v for v,c in d[k]],float)*lp, np.log(np.array([c for v,c in d[k]],float))) for k in 'LPQ'}
    ex=sorted(p for p in set(d['mp']) if p not in d['ps'])
    def ls(k,M):
        X=M@arr[k][0].T+arr[k][1]; mx=X.max(1,keepdims=True)
        return mx[:,0]+np.log(np.exp(X-mx).sum(1))
    for sub in itertools.product([0,1],repeat=len(ex)):
        pi=set(d['pi'])|{p for p,s in zip(ex,sub) if s}
        a=np.array([p in pi for p in d['mp']],float)
        for k in (1,2,3):
          for c in itertools.combinations(range(m),k):
            if k==3 and len(set(a[list(c)]))==1: continue
            g=np.array(list(itertools.product(grid1 if k<3 else grid1[::3],repeat=k)),float)
            N=np.zeros((len(g),m)); N[:,list(c)]=g
            r=ls('L',N)-ls('P',N*a)-ls('Q',N*(1-a))
            j=int(np.argmax(r))
            best.append((r[j],d['name'],sorted(pi),N[j].astype(int).tolist(),d['mp'],d['md']))
            if r[j]>-1e-12:
                f=exact(d,N[j].astype(int).tolist(),pi)
                if f>1: print("HIT",f,float(f),best[-1],flush=True)
    if len(best)>5000: best=sorted(best,key=lambda t:-t[0])[:100]
best.sort(key=lambda t:-t[0])
print("records",nrec)
for b in best[:15]: print(math.exp(b[0]),*b[1:])
