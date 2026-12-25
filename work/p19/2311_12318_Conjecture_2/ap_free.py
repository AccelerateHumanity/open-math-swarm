# max size of A in Z_N containing no set {x,2x,...,dx} (the cube of the multiset {x,...,x})
import sys
from ortools.sat.python import cp_model
def solve(d,N):
    m=cp_model.CpModel(); v=[m.NewBoolVar(f"a{i}") for i in range(N)]
    cons=set()
    for x in range(N):
        s=frozenset((j*x)%N for j in range(1,d+1))
        cons.add(s)
    for s in cons: m.Add(sum(v[i] for i in s)<=len(s)-1)
    m.Maximize(sum(v)); sol=cp_model.CpSolver(); sol.parameters.max_time_in_seconds=60; sol.parameters.num_workers=1
    r=sol.Solve(m); return sol.ObjectiveValue(), r==cp_model.OPTIMAL
for d in range(2,9):
    for N in range(d,int(sys.argv[1])+1,d):
        val,opt=solve(d,N); b=(d-1)*N//d
        print(d,N,val,b,"OPT" if opt else "?", "VIOL" if val>b else "")
