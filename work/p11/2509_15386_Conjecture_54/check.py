"""Exact check of GC(K_{n1..nm}) = formula, by integer programming.
A gc-partition only matters through the trace T (set of parts met) of each class;
x_T = number of classes with trace T, y_T = [x_T>0].  Surplus vertices of a part can be
added to a class already meeting it, so the constraints are sum_{T containing i} x_T <= n_i."""
import itertools, sys
from ortools.sat.python import cp_model
def formula(n):
    m=len(n); return max(t+sum(n[i]-t+1 for i in range(t)) for t in range(1,m+1) if n[-1]>=t)
def gc(n):
    m=len(n); full=(1<<m)-1; M=cp_model.CpModel()
    x={T:M.NewIntVar(0,max(n),'') for T in range(1,full)}
    y={T:M.NewBoolVar('') for T in range(1,full)}
    for T in x:
        M.Add(x[T]<=max(n)*y[T]); M.Add(x[T]>=y[T])
        M.Add(sum(y[U] for U in x if U|T==full)>=y[T])
    for i in range(m): M.Add(sum(x[T] for T in x if T>>i&1)<=n[i])
    M.Add(sum(x.values())>=1); M.Maximize(sum(x.values()))
    s=cp_model.CpSolver(); s.parameters.num_workers=2
    assert s.Solve(M)==cp_model.OPTIMAL
    return round(s.ObjectiveValue())
cnt=0
for m,N in ((2,7),(3,7),(4,6),(5,4)):
    for n in itertools.combinations_with_replacement(range(N,0,-1),m):
        assert gc(n)==formula(n),(n,gc(n),formula(n)); cnt+=1
    print(m,N,"ok",flush=True)
print("all",cnt,"cases agree")
