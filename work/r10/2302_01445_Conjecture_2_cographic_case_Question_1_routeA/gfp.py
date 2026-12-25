"""(P+) test for random GF(p)-representable matroids [I | M], A = first r columns, B = last r.
Circuits = minimal dependent subsets (by brute-force rank). SAT encoding as in satp.py."""
import sys,random,itertools,time
from pysat.solvers import Solver
from pysat.card import CardEnc
def rank(vecs,p):
    rows=[list(v) for v in vecs];rk=0;n=len(rows[0]) if rows else 0
    for c in range(n):
        piv=next((i for i in range(rk,len(rows)) if rows[i][c]%p),None)
        if piv is None:continue
        rows[rk],rows[piv]=rows[piv],rows[rk];iv=pow(rows[rk][c],p-2,p)
        rows[rk]=[x*iv%p for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]%p:
                f=rows[i][c];rows[i]=[(x-f*y)%p for x,y in zip(rows[i],rows[rk])]
        rk+=1
    return rk
def test(cols,r,p):
    n=2*r;dep=[]
    for X in sorted(range(1,1<<n),key=lambda X:bin(X).count('1')):
        if any(d&X==d for d in dep):continue
        if rank([cols[i] for i in range(n) if X>>i&1],p)<bin(X).count('1'):dep.append(X)
    v=lambda a,b:a*r+b+1;S=Solver(name='cadical153');top=r*r
    for i in range(r):
        for L in ([v(i,b) for b in range(r)],[v(a,i) for a in range(r)]):
            e=CardEnc.atmost(L,2,top_id=top,encoding=1);top=max(top,e.nv)
            for c in e.clauses:S.add_clause(c)
    e=CardEnc.atmost(list(range(1,r*r+1)),2*r-1,top_id=top,encoding=1);top=max(top,e.nv)
    for c in e.clauses:S.add_clause(c)
    for X in dep:
        S.add_clause([v(a,b) for a in range(r) if X>>a&1 for b in range(r) if X>>(r+b)&1])
    while S.solve():
        m=[x for x in S.get_model()[:r*r] if x>0]
        par={}
        def f(x):
            while par.get(x,x)!=x:x=par[x]
            return x
        cyc=None
        for x in m:
            a,b=divmod(x-1,r);u,w=f(('a',a)),f(('b',b))
            if u==w:cyc=True;break
            par[u]=w
        if not cyc:return True
        # forbid whole edge set's cycles: find a cycle exactly
        import networkx as nx
        g=nx.Graph();g.add_edges_from([(('a',(x-1)//r),('b',(x-1)%r),{'x':x}) for x in m])
        for cy in nx.cycle_basis(g):
            es=[g[cy[i]][cy[(i+1)%len(cy)]]['x'] for i in range(len(cy))];S.add_clause([-x for x in es])
    return False
if __name__=='__main__':
    r,p,seed,T=map(int,sys.argv[1:5]);rng=random.Random(seed);t0=time.time();k=0
    while time.time()-t0<T:
        while 1:
            # sparse-ish random entries to get many small circuits
            d=rng.choice([0.3,0.5,0.7,1.0])
            M=[[ (rng.randrange(1,p) if rng.random()<d else 0) for _ in range(r)] for _ in range(r)]
            if rank(M,p)==r:break
        cols=[[int(i==j) for i in range(r)] for j in range(r)]+[[M[i][j] for i in range(r)] for j in range(r)]
        if not test(cols,r,p):print('UNSAT',r,p,M,flush=True)
        k+=1
    print('done',r,p,k)
