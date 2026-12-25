# CEGAR: is there H<=C_n^k, min deg>=k+1, non-Hamiltonian? adversary removes R with max degree k-1
import sys,time,itertools
from pysat.solvers import Cadical153,Glucose4
from pysat.card import CardEnc,EncType
def ham(n,k,H,pos):
    # DFS w/ SAT-free: use simple SAT 2-factor + subtour cuts
    return None
def solve(n,k,limit):
    E=[];ix={}
    for i in range(n):
        for d in range(1,k+1):
            j=(i+d)%n;e=(min(i,j),max(i,j))
            if e not in ix: ix[e]=len(E)+1;E.append(e)
    m=len(E);adj=[[ix[e] for e in E if v in e] for v in range(n)]
    adv=Glucose4();top=m
    for v in range(n):
        c=CardEnc.atmost(adj[v],k-1,top_id=top,encoding=EncType.seqcounter);top=max(top,c.nv)
        for cl in c.clauses: adv.add_clause(cl)
    hs=Glucose4();t2=m
    for v in range(n):
        c=CardEnc.equals(adj[v],2,top_id=t2,encoding=EncType.seqcounter);t2=max(t2,c.nv)
        for cl in c.clauses: hs.add_clause(cl)
    t0=time.time();it=0
    while time.time()-t0<limit:
        if not adv.solve(): return 'none',it,time.time()-t0
        R=set(l for l in adv.get_model()[:m] if l>0);it+=1
        while True:
            if not hs.solve(assumptions=[-r for r in R]): return 'COUNTEREXAMPLE',[E[r-1] for r in R],n,k
            F=[l for l in hs.get_model()[:m] if l>0];nb={v:[] for v in range(n)}
            for l in F:
                a,b=E[l-1];nb[a].append(b);nb[b].append(a)
            seen=set();comps=[]
            for v in range(n):
                if v in seen: continue
                c=[v];seen.add(v);st=[v]
                while st:
                    a=st.pop()
                    for b in nb[a]:
                        if b not in seen: seen.add(b);c.append(b);st.append(b)
                comps.append(set(c))
            if len(comps)==1: break
            for c in comps: hs.add_clause([i+1 for i,(a,b) in enumerate(E) if (a in c)!=(b in c)])
        # add all rotations/reflections of the Hamilton cycle
        for s in range(n):
            for r in (1,-1):
                adv.add_clause([ix[tuple(sorted(((r*E[l-1][0]+s)%n,(r*E[l-1][1]+s)%n)))] for l in F])
    return 'timeout',it
for k,ns in ((2,range(6,26,3)),(3,range(8,17)),(4,range(10,15))):
    for n in ns: print(k,n,solve(n,k,25),flush=True)
