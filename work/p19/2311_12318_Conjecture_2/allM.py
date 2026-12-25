# max d-cube-free subset of Z_M for ALL M (not only d|M); conjecture implies d*|A| <= (d-1)*M (lift to Z_{dM})
import itertools, sys
from ortools.sat.python import cp_model
def cubes(d,N):
    cs=set()
    def rec(start,k,part):
        if k==d:
            cs.add(frozenset(part[1:])); return
        for a in range(start,N):
            np_=part+[(p+a)%N for p in part]
            if 0 in np_[1:]: continue
            rec(a,k+1,np_)
    rec(1,0,[0]); return cs
def solve(d,N,tl):
    cs=cubes(d,N)
    m=cp_model.CpModel(); v=[m.NewBoolVar("") for i in range(N)]
    m.Add(v[0]==0)
    for s in cs: m.Add(sum(v[i] for i in s)<=len(s)-1)
    m.Maximize(sum(v)); sol=cp_model.CpSolver(); sol.parameters.max_time_in_seconds=tl; sol.parameters.num_workers=1
    r=sol.Solve(m)
    A=[i for i in range(N) if sol.Value(v[i])]
    return int(sol.ObjectiveValue()), int(sol.BestObjectiveBound()), r==cp_model.OPTIMAL, A
d=int(sys.argv[1]); Mmax=int(sys.argv[2]); tl=float(sys.argv[3])
for N in range(2,Mmax+1):
    val,bd,opt,A=solve(d,N,tl)
    flag = "VIOL" if d*val>(d-1)*N else ""
    print(d,N,val,bd,"%.4f"%(val/N),"OPT" if opt else "?",flag, A if flag else "",flush=True)
