# Independent check: decoding definition by brute force on balls, exact optimum by CP-SAT.
import itertools,sys
from ortools.sat.python import cp_model
def rows(s,k): # letter i -> column 0^(k-i)1^i, top entry = row 0
    cols=[[0]*(k-i)+[1]*i for i in s]
    return [tuple(c[j] for c in cols) for j in range(k)]
def ball(r,e): return {q for q in itertools.product((0,1),repeat=len(r)) if sum(a!=b for a,b in zip(q,r))<=e}
def S(k,n,e):
    W=list(itertools.product(range(k+1),repeat=n)); R=[rows(s,k) for s in W]
    B={(r,x):ball(r,x) for r in itertools.product((0,1),repeat=n) for x in set(e)}
    meet={(a,b,x):bool(B[a,x]&B[b,x]) for (a,x) in B for (b,y) in B if x==y}
    N=len(W); m=cp_model.CpModel(); v=[m.NewBoolVar('') for _ in W]
    adj=[set() for _ in W]
    for i in range(N):
        for j in range(i):
            if all(meet[R[i][t],R[j][t],e[t]] for t in range(k)): adj[i].add(j);adj[j].add(i)
    # greedy clique edge cover
    left={(i,j) for i in range(N) for j in adj[i] if i<j}
    while left:
        i,j=min(left); c=[i,j]; cand=adj[i]&adj[j]
        while cand:
            x=max(cand,key=lambda y:sum((min(y,z),max(y,z)) in left for z in c)); c.append(x); cand=cand&adj[x]
        for p in itertools.combinations(sorted(c),2): left.discard(p)
        m.AddAtMostOne(v[x] for x in c)
    m.Maximize(sum(v)); s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=300
    st=s.Solve(m); return s.StatusName(st),int(s.ObjectiveValue()),s.BestObjectiveBound()
print("letter columns k=3:",[rows((i,),3) for i in range(4)])
for e in [(1,1,0),(0,1,1),(1,0,1)]: print(e,S(3,4,e),flush=True)
