# lazy SAT for Conj 7.4 of 2609.13764
import random,sys,time
from pysat.solvers import Cadical153, Glucose4
def occs(s,limit=60):
    n=len(s); out=[]
    for k in range(3,n):
        d=s[k]
        for i in range(k-3,-1,-1):
            a=s[i]
            if a>=d: continue
            b=-1;c=10**9;pb=pc=0;ok=True
            for j in range(i+1,k):
                v=s[j]
                if a<v<d: ok=False;break
                if v<a:
                    if v>b:b=v;pb=j
                elif v<c:c=v;pc=j
            if not ok: continue
            if b>=0 and c<10**9 and pb<pc: out.append((i,pb,pc,k))
    return out
def solve(pi,tmax=60):
    m=len(pi);N=2*m-1
    S=Glucose4(); x={}
    c=0
    for g in range(m-1):
        for v in range(m-1): c+=1; x[g,v]=c
    for g in range(m-1):
        S.add_clause([x[g,v] for v in range(m-1)])
        for v in range(m-1):
            for w in range(v): S.add_clause([-x[g,v],-x[g,w]]); S.add_clause([-x[v,g],-x[w,g]])
    for v in range(m-1): S.add_clause([x[g,v] for g in range(m-1)])
    t=time.time(); it=0
    while time.time()-t<tmax:
        it+=1
        if not S.solve(): return False,it
        mod=set(l for l in S.get_model() if l>0)
        s=[0]*N
        for i in range(m): s[2*i]=2*pi[i]-1
        for g in range(m-1):
            for v in range(m-1):
                if x[g,v] in mod: s[2*g+1]=2*v+2
        O=occs(s)
        if not O: return s,it
        for (i,b,c_,k) in O:
            lo,hi=s[b],s[c_]; cl=[]
            for p in (i,b,c_,k):
                if p&1: cl.append(-x[p//2,s[p]//2-1])
            for p in range(i+1,k):
                if p&1:
                    for v in range(lo+1,hi):
                        if v%2==0 and p not in (b,c_): cl.append(x[p//2,v//2-1])
            S.add_clause(cl)
    return None,it
if __name__=="__main__":
    random.seed(1)
    for m in (10,14,18,22,26):
        t=time.time();mx=0;res={}
        for _ in range(12):
            p=list(range(1,m+1));random.shuffle(p);r,it=solve(p,15);mx=max(mx,it)
            k="ok" if r else str(r);res[k]=res.get(k,0)+1
            if r is False: print("COUNTEREXAMPLE",p,flush=True)
        print(m,res,mx,round(time.time()-t,1),flush=True)
