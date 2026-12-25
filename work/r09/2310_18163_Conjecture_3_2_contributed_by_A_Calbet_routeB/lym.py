# Variable-size ("Kraft") version: maximise sum 2^{-|A_i u B_i|} over systems on [N] with
# |A_i n B_i|=2 and A_i n B_j not contained in any A_k n B_k (i != j).  The conjecture implies <= 1/2.
import sys, itertools, networkx as nx
from networkx.generators.atlas import graph_atlas_g
from ortools.sat.python import cp_model
N=int(sys.argv[1]); TL=float(sys.argv[2]); p=eval(sys.argv[3]) if len(sys.argv)>3 else None
best=0
for g in graph_atlas_g():
    if g.number_of_nodes()!=N or g.number_of_edges()==0: continue
    E=[(1<<u)|(1<<v) for u,v in g.edges()]
    bad={0}|set(E)|{1<<u for e in g.edges() for u in e}
    P=[]
    for C in E:
        rest=[i for i in range(N) if not C>>i&1]
        for st in itertools.product(range(3),repeat=N-2):
            A=C|sum(1<<r for r,s in zip(rest,st) if s==1); B=C|sum(1<<r for r,s in zip(rest,st) if s==2)
            P.append((A,B))
    m=cp_model.CpModel(); x=[m.NewBoolVar('') for _ in P]
    for i in range(len(P)):
        for j in range(i):
            if (P[i][0]&P[j][1]) in bad or (P[j][0]&P[i][1]) in bad: m.AddBoolOr([x[i].Not(),x[j].Not()])
    from math import comb
    f=lambda a,b: sum(2**(i-2)*comb(a+b-2*i,a-i) for i in range(2,min(a,b)+1))
    from math import lcm
    full=lcm(*[f(a,b) for a in range(2,N+1) for b in range(2,N+3-a)]); w=[full//f(bin(A).count("1"),bin(B).count("1")) for A,B in P]
    # Bollobas/Kraft redundant bound from random 2-colourings: D_i in A side, B_i in B side are disjoint events up to chains -- not used
    m.Maximize(sum(a*b for a,b in zip(w,x)))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=TL; s.parameters.num_workers=3
    r=s.Solve(m); v=s.ObjectiveValue()/full
    if v>=best-1e-9 or s.StatusName(r)!='OPTIMAL':
        best=max(best,v); print(sorted(g.edges()),s.StatusName(r),v,s.BestObjectiveBound()/full,flush=True)
        if v>1: print([(bin(A),bin(B)) for (A,B),y in zip(P,x) if s.Value(y)])
print('max',best)
