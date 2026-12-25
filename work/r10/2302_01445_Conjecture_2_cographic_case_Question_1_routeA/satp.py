"""SAT test of property (P+) for a binary matroid [I|M] (r x 2r), M invertible, columns as bitmasks.
x[a][b]=1 iff a,b consecutive. degrees<=2, every circuit has an edge, no cycles (added lazily).
UNSAT => no alternating linear forest covers the circuits => (P+) fails."""
import itertools,random,sys,time
from pysat.solvers import Solver
from pysat.card import CardEnc
def circuits(M):
    r=len(M); vec={}
    sums=[0]*(1<<r)
    for T in range(1,1<<r):
        l=T&-T; sums[T]=sums[T^l]^M[l.bit_length()-1]
    ws=[(T,sums[T]) for T in range(1,1<<r)]
    ws.sort(key=lambda p:bin(p[0]).count('1')+bin(p[1]).count('1'))
    return ws   # all codewords (supports T in B, U in A), sorted by weight
def minimal(ws,r):
    out=[]
    for T,U in ws:
        c=T|U<<r
        if not any(d&c==d for d in out): out.append(c)
    return [(c&((1<<r)-1),c>>r) for c in out]
def solve(M,name='cadical153',cyc=True,mini=True):
    r=len(M); ws=circuits(M)
    if mini: ws=minimal(ws,r)
    v=lambda a,b:a*r+b+1
    S=Solver(name=name); top=r*r
    for i in range(r):
        for L in ([v(i,b) for b in range(r)],[v(a,i) for a in range(r)]):
            e=CardEnc.atmost(L,2,top_id=top,encoding=1); top=max(top,e.nv)
            for c in e.clauses:S.add_clause(c)
    e=CardEnc.atmost(list(range(1,r*r+1)),2*r-1,top_id=top,encoding=1)
    if cyc:
        top=max(top,e.nv)
        for c in e.clauses:S.add_clause(c)
    for T,U in ws:
        S.add_clause([v(a,b) for a in range(r) if U>>a&1 for b in range(r) if T>>b&1])
    n=0
    while S.solve():
        m=set(x for x in S.get_model()[:r*r] if x>0)
        if not cyc:return 'SAT',m
        adj={}
        for x in m:
            a,b=divmod(x-1,r);adj.setdefault(('a',a),[]).append((('b',b),x));adj.setdefault(('b',b),[]).append((('a',a),x))
        seen=set();bad=False
        for s in adj:
            if s in seen:continue
            comp=[s];seen.add(s);es=set()
            for u in comp:
                for w,x in adj[u]:
                    es.add(x)
                    if w not in seen:seen.add(w);comp.append(w)
            if len(es)>=len(comp):S.add_clause([-x for x in es]);bad=True;n+=1
        if not bad:return 'SAT',m
    return 'UNSAT',n
def inv(M):
    v=list(M);r=len(v);k=0
    for b in range(r):
        p=next((i for i in range(k,r) if v[i]>>b&1),None)
        if p is None:return False
        v[p],v[k]=v[k],v[p]
        for i in range(r):
            if i!=k and v[i]>>b&1:v[i]^=v[k]
        k+=1
    return True
if __name__=='__main__':
    r,seed,N=map(int,sys.argv[1:4]);random.seed(seed)
    for _ in range(N):
        while 1:
            M=[random.getrandbits(r) for _ in range(r)]
            if inv(M):break
        t=time.time();s,x=solve(M);print(r,s,round(time.time()-t,2),x if s=='UNSAT' else '',M if s=='UNSAT' else '',flush=True)
