# Exact minimum identifying code on each hexagonal-grid quotient with n cells (independent constraint builder).
# usage: exact.py n seconds ; asks CP-SAT for a code of size < 53*2n/126.
import sys
from ortools.sat.python import cp_model
def nb(v):
    x,y=v; return [(x+1,y),(x-1,y),(x,y+1) if (x+y)%2==0 else (x,y-1)]
def cl(v): return set(nb(v))|{v}
n=int(sys.argv[1]); T=float(sys.argv[2]); K=(53*2*n-1)//126
def lin(p,g): return (p[0]*g[0]+p[1]*g[2],p[0]*g[1]+p[1]*g[3])
def hnf(p,q):
    (a,b),(c,d)=p,q
    while b: k=d//b; a,b,c,d=c-k*a,d-k*b,a,b
    a=abs(a)
    if d<0:c,d=-c,-d
    return (a,c%a,d)
G=[(1,0,0,1)]
for g in G:
    for h in ((0,1,1,0),(-1,0,-1,1)):
        r=lin(g[:2],h)+lin(g[2:],h)
        if r not in G: G.append(r)
assert len(G)==6
seen=set()
for d in range(1,n+1):
    if n%d: continue
    for s in range(d):
        m=n//d; seen.add(min(hnf(lin((d,0),g),lin((s,m),g)) for g in G))
for d,s,m in sorted(seen):
    def idx(v):
        x,y=v; t=(x+y)%2; x-=t; a,b=(x+y)//2,(x-y)//2
        # local coordinates with B offsets 0,-e1,-e2: A+(0,1)=B(a,b-1), A-(1,0)=B(a-1,b-1); basis f1=(1,1), f2=(0,1) of (a,b)
        u,w=a,b-a   # (a,b)=u*(1,1)+w*(0,1)
        q=w//m; w-=q*m; u-=q*s; return (u%d,w,t)
    M=cp_model.CpModel(); X={(a,b,t):M.NewBoolVar('') for a in range(d) for b in range(m) for t in (0,1)}
    cons=set(); done=set()
    for x in range(-2*n-2,2*n+3):
        for y in range(-2*n-2,2*n+3):
            v=(x,y)
            if idx(v) in done: continue
            done.add(idx(v)); cons.add(frozenset(map(idx,cl(v))))
            for z in {q for p in nb(v) for q in cl(p)}-{v}: cons.add(frozenset(map(idx,cl(v)^cl(z))))
    assert len(done)==2*n
    for c in cons: M.AddBoolOr([X[i] for i in c])
    M.Add(sum(X.values())<=K); M.AddBoolOr([X[0,0,0],X[0,0,1]])if False else None
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=T; S.parameters.num_workers=1; S.parameters.symmetry_level=2
    r=S.Solve(M); print(n,2*n,K,(d,s,m),S.StatusName(r),round(S.WallTime(),1),flush=True)
