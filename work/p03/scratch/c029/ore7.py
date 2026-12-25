# Ore per-graph rainbow Hamilton cycle, n=7: lazy clauses (Hall/matching oracle)
import itertools as I,time,sys
from pysat.solvers import Cadical153,Glucose4
from pysat.card import CardEnc
n=int(sys.argv[1]);V=range(n);E=list(I.combinations(V,2));S=Glucose4(incr=False)
x={(i,e):i*len(E)+j+1 for i in range(n) for j,e in enumerate(E)};top=n*len(E)
f=lambda a,b:(min(a,b),max(a,b))
for i in V:
    for u,w in E:
        L=[x[i,f(u,z)] for z in V if z not in(u,w)]+[x[i,f(w,z)] for z in V if z not in(u,w)]
        C=CardEnc.atleast(L,n,top_id=top,encoding=1);top=max(top,C.nv)
        for cl in C.clauses:S.add_clause(cl+[x[i,(u,w)]])
cyc=[[f(c[i],c[(i+1)%n]) for i in V] for q in I.permutations(range(1,n)) if q[0]<q[-1] for c in [(0,)+q]]
def match(adj):
    m={}
    def go(j,seen):
        for c in adj[j]:
            if c not in seen:
                seen.add(c)
                if c not in m or go(m[c],seen): m[c]=j;return True
        return False
    for j in V:
        if not go(j,set()):return None
    return m
t0=time.time();it=0
while S.solve():
    M=set(S.get_model());it+=1;k=0
    import random;random.shuffle(cyc)
    for c in cyc:
        m=match([random.sample(a,len(a)) for a in ([i for i in V if x[i,e] in M] for e in c)])
        if m: S.add_clause([-x[i,c[j]] for i,j in m.items()]);k+=1
        if k>=60:break
    if not k: print("COUNTEREXAMPLE",[[e for e in E if x[i,e] in M] for i in V]);break
    if it%200==0:print(it,round(time.time()-t0),flush=True)
else: print("n",n,"UNSAT: no counterexample",it,time.time()-t0)
