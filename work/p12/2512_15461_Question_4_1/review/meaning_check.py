"""Independent check from Definitions 1.1, 1.3, 1.4 (does not use check.py).
Enumerates all k-matchings on [n] as edge sets, solves min hitting set with CP-SAT,
and tests the write-up's construction against the enumerated matchings."""
from itertools import combinations
from ortools.sat.python import cp_model
def typ(e,f):
    (x,y),(u,v)=e,f
    A=set(range(x,y+1));B=set(range(u,v+1))
    return 'S' if not A&B else 'N' if A<=B or B<=A else 'C'
def pms(vs):
    if not vs: yield (); return
    for i in range(1,len(vs)):
        for r in pms(vs[1:i]+vs[i+1:]): yield ((vs[0],vs[i]),)+r
def fams(n,k):
    pats=[(m,{typ(a,b) for a,b in combinations(m,2)}) for m in pms(tuple(range(2*k)))]
    nest=[m for m,t in pats if t<={'N'}]; cross=[m for m,t in pats if t<={'C'}]
    ns=[m for m,t in pats if 'S' not in t]
    cp=lambda F:[frozenset((V[a],V[b]) for a,b in m) for m in F for V in combinations(range(1,n+1),2*k)]
    return (nest,cross,ns),cp(nest+cross),cp(ns)
def ex(n,H):
    M=cp_model.CpModel();z={e:M.NewBoolVar(str(e)) for e in combinations(range(1,n+1),2)}
    for h in H: M.AddBoolOr([z[e].Not() for e in h])
    M.Maximize(sum(z.values()));S=cp_model.CpSolver();S.parameters.num_workers=2;S.parameters.max_time_in_seconds=150
    st=S.Solve(M);return int(S.ObjectiveValue()),int(S.BestObjectiveBound()),S.StatusName(st)
def cons(n,k):
    m=(k-1)//2;mid=lambda v:m<v<=n-m
    return {(x,y) for x,y in combinations(range(1,n+1),2) if not(mid(x) and mid(y)) or y-x<=k-1 or (k%2==0 and y-x==k and (x-m)%2)}
def table(n,k): r=(n+1)%k; return (3*(k-1)*n-(2*k-1-r)*(k-1+r))//2
for k,ns in [(1,(2,3,4)),(2,(4,5,6,7)),(3,(6,7,8,9)),(4,(8,9))]:
    for n in ns:
        p,A,B=fams(n,k)
        G=cons(n,k) if k>2 else None
        print(k,n,'patterns nest/cross/notsep',*map(len,p),'L',ex(n,A),'R',ex(n,B),'table',table(n,k),
          'constr',G and (len(G),not any(h<=G for h in A)),flush=True)
for k,n in [(3,12),(3,15),(4,12),(5,13),(6,14)]:
    m=None;from itertools import combinations as c
    nest=[(i,2*k-1-i) for i in range(k)];cr=[(i,k+i) for i in range(k)];G=cons(n,k)
    ok=not any(all((V[a],V[b]) in G for a,b in q) for q in(nest,cr) for V in c(range(1,n+1),2*k))
    print('large',k,n,len(G),'avoids',ok,'table R',table(n,k),flush=True)
