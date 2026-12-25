"""For each e, the least length w at which M words over {0,1,2} exist that are pairwise
at distance >= 2e+1 in row A=[s>=2] or in row B=[s>=1]  (i.e. S_2(w;(e,e)) >= M)."""
import itertools, sys
from ortools.sat.python import cp_model
def least(M,e):
    m=cp_model.CpModel(); types=list(itertools.product(range(3),repeat=M))
    v=[m.NewIntVar(0,4*e+4,'') for _ in types]; w=sum(v)
    for i,j in itertools.combinations(range(M),2):
        b=m.NewBoolVar('')
        m.Add(sum(v[a] for a,t in enumerate(types) if (t[i]>=2)!=(t[j]>=2))>=2*e+1).OnlyEnforceIf(b)
        m.Add(sum(v[a] for a,t in enumerate(types) if (t[i]>=1)!=(t[j]>=1))>=2*e+1).OnlyEnforceIf(b.Not())
    m.Add(w<=4*e+4); m.Minimize(w)
    s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=60
    r=s.Solve(m); 
    if r not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return s.StatusName(r),None,None
    words=['']*M
    for a,t in enumerate(types):
        for _ in range(s.Value(v[a])):
            for i in range(M): words[i]+=str(t[i])
    return s.StatusName(r),len(words[0]),words
for e in range(1,14):
    for M in (4,5):
        print(e,'range n',2*e+1,3*e+1,'M',M,*least(M,e),flush=True)
