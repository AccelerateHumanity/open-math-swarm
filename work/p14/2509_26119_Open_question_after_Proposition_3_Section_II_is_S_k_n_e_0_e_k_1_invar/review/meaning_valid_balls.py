# Robustness: same optimum if only VALID received words (nondecreasing columns) are counted,
# i.e. disjointness of the paper's composite balls B_{k,e}(s) (Section III).
import itertools
from ortools.sat.python import cp_model
def rows(s,k): return [tuple(int(k-j<=a) for a in s) for j in range(k)]
def S(k,n,e):
    W=list(itertools.product(range(k+1),repeat=n)); R=[rows(s,k) for s in W]
    d=lambda a,b:sum(x!=y for x,y in zip(a,b))
    m=cp_model.CpModel(); v=[m.NewBoolVar('') for _ in W]
    for y in R: m.AddAtMostOne(v[i] for i in range(len(W)) if all(d(R[i][j],y[j])<=e[j] for j in range(k)))
    m.Maximize(sum(v)); s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=250
    st=s.Solve(m); return s.StatusName(st),int(s.ObjectiveValue()),s.BestObjectiveBound()
for e in [(1,1,0),(1,0,1)]: print(e,S(3,4,e),flush=True)
