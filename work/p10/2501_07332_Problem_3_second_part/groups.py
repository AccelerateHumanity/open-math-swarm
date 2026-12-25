"""SAT search: translation-invariant m-colour Ramsey representations over abelian groups Z_n1 x Z_n2 x ...
usage: groups.py m Nmin Nmax seconds_per_group"""
import sys, itertools, threading, time
from pysat.solvers import Cadical153, Glucose4
m,lo,hi,tl=map(int,sys.argv[1:5])
def factor_types(n):
    # all abelian groups of order n, as tuples of prime powers
    f=[];d=2
    while n>1:
        e=0
        while n%d==0: n//=d;e+=1
        if e: f.append((d,e))
        d+=1
    def parts(e,mx):
        if e==0: yield ()
        for i in range(min(e,mx),0,-1):
            for r in parts(e-i,i): yield (i,)+r
    for c in itertools.product(*[[tuple(p**i for i in q) for q in parts(e,e)] for p,e in f]): yield sum(c,())
def run(G):
    E=list(itertools.product(*[range(k) for k in G])); idx={e:i for i,e in enumerate(E)}
    add=lambda a,b:tuple((x+y)%k for x,y,k in zip(a,b,G)); neg=lambda a:tuple(-x%k for x,k in zip(a,G))
    rep={e:min(idx[e],idx[neg(e)]) for e in E}
    cnt=[0]; var={}
    def v(e,c):
        k=(rep[e],c)
        if k not in var: cnt[0]+=1; var[k]=cnt[0]
        return var[k]
    zero=E[0]; NZ=E[1:]; cl=[]
    for e in NZ:
        if rep[e]!=idx[e]: continue
        cl.append([v(e,c) for c in range(m)])
        for a in range(m):
            for b in range(a): cl.append([-v(e,a),-v(e,b)])
    for x in NZ:
        for y in NZ:
            z=add(x,y)
            if z!=zero and idx[x]<=idx[y]:
                for c in range(m): cl.append(list({-v(x,c),-v(y,c),-v(z,c)}))
    for d in NZ:
        if rep[d]!=idx[d]: continue
        for a in range(m):
            for b in range(a,m):
                ws=[]
                for z in NZ:
                    y=add(d,neg(z))
                    if y==zero: continue
                    if a==b and idx[z]>idx[y]: continue
                    cnt[0]+=1; w=cnt[0]; cl.append([-w,v(z,a)]); cl.append([-w,v(y,b)]); ws.append(w)
                cl.append(ws+([v(d,a)] if a==b else []))
    cl.append([v(E[-1],0)])
    s=Glucose4(bootstrap_with=cl); t=threading.Timer(tl,s.interrupt); t.start()
    r=s.solve_limited(expect_interrupt=True); t.cancel()
    out=None
    if r:
        M=set(x for x in s.get_model() if x>0)
        out=[[e if len(G)>1 else e[0] for e in NZ if v(e,c) in M] for c in range(m)]
    s.delete(); return r,out
for N in range(lo,hi+1):
    for G in factor_types(N):
        t=time.time(); r,o=run(G)
        print(m,N,G,{True:"SAT",False:"UNSAT",None:"timeout"}[r],round(time.time()-t,1),o if o else "",flush=True)
