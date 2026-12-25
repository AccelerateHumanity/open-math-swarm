import sys,json,math,itertools
import numpy as np
from fractions import Fraction
from collections import defaultdict
R=int(sys.argv[1]); files=sys.argv[2:]
def exact(d,n,pi):
    def S(T,use):
        return sum(c*math.prod(p**(k*f) for p,k,f,u in zip(d['mp'],n,v,use) if u) for v,c in T)
    a=[p in pi for p in d['mp']]; b=[not x for x in a]
    return Fraction(S(d['L'],[1]*len(n)), S(d['P'],a)*S(d['Q'],b))
best=[]; nrec=0; hits=0
for fn in files:
  for line in open(fn):
    try: d=json.loads(line)
    except Exception: print("BADLINE",fn); continue
    nrec+=1
    m=len(d['mp'])
    if m==0: continue
    lp=np.log(np.array(d['mp'],float))
    ex=sorted(p for p in set(d['mp']) if p not in d['ps'])
    for sub in itertools.product([0,1],repeat=len(ex)):
        pi=set(d['pi'])|{p for p,s in zip(ex,sub) if s}
        a=[p in pi for p in d['mp']]
        for k in ((1,2,3) if m<=22 else (1,2)):
          for c in itertools.combinations(range(m),k):
            if k==3 and len(set(a[i] for i in c))==1: continue
            coef=defaultdict(int)
            for v,cnt in d['L']: coef[tuple(v[i] for i in c)]+=cnt
            P=defaultdict(int);Q=defaultdict(int)
            for v,cnt in d['P']: P[tuple(v[i] if a[i] else 0 for i in c)]+=cnt
            for v,cnt in d['Q']: Q[tuple(0 if a[i] else v[i] for i in c)]+=cnt
            for u,cu in P.items():
                for w,cw in Q.items(): coef[tuple(x+y for x,y in zip(u,w))]-=cu*cw
            pos=[(np.array(v,float)*lp[list(c)],math.log(x)) for v,x in coef.items() if x>0]
            neg=[(np.array(v,float)*lp[list(c)],math.log(-x)) for v,x in coef.items() if x<0]
            if not pos: continue
            gr=np.arange(0,R+1) if k<3 else np.arange(0,R+1,2)
            g=np.array(list(itertools.product(gr,repeat=k)),float)
            def lse(T):
                X=g@np.array([t[0] for t in T]).T+np.array([t[1] for t in T]); mx=X.max(1,keepdims=True)
                return mx[:,0]+np.log(np.exp(X-mx).sum(1))
            r=lse(pos)-(lse(neg) if neg else -np.inf)
            j=int(np.argmax(r))
            N=[0]*m
            for i,ci in enumerate(c): N[ci]=int(g[j][i])
            best.append((r[j],d['name'],sorted(pi),N,d['mp'],d['md']))
            if r[j]>-1e-9:
                f=exact(d,N,pi)
                if f>1: hits+=1; print("HIT",f,float(f),best[-1],flush=True)
    if len(best)>5000: best=sorted(best,key=lambda t:-t[0])[:100]
best.sort(key=lambda t:-t[0])
print("records",nrec,"hits",hits)
for b in best[:12]: print("pos/neg=%.6f"%math.exp(b[0]),*b[1:])
