# e(n,s) via CP-SAT, F an up-set and shifted (both WLOG); only partitions of [n] into s parts need excluding
import sys,itertools as I
from ortools.sat.python import cp_model
n=int(sys.argv[1]);s=int(sys.argv[2]);tl=float(sys.argv[3])
N=1<<n;m=cp_model.CpModel();x=[m.NewBoolVar(f"x{a}") for a in range(N)]
for a in range(N):
    for j in range(n):
        if not a>>j&1: m.AddImplication(x[a],x[a|1<<j])          # up-set
    for i in range(n):
        for j in range(i+1,n):
            if a>>j&1 and not a>>i&1: m.AddImplication(x[a],x[a^(1<<j)^(1<<i)])  # shift j->i
# partitions into s nonempty blocks (canonical labelling: block of element 0 is 0, ...)
def parts():
    lab=[0]*n
    def rec(k,mx):
        if k==n:
            if mx==s-1:
                B=[0]*s
                for e in range(n):B[lab[e]]|=1<<e
                yield B
            return
        for b in range(min(mx+2,s)):
            lab[k]=b;yield from rec(k+1,max(mx,b))
    lab[0]=0;yield from rec(1,0)
c=0
for B in parts(): m.AddBoolOr([x[b].Not() for b in B]);c+=1
m.Maximize(sum(x))
S=cp_model.CpSolver();S.parameters.max_time_in_seconds=tl;S.parameters.num_workers=2
r=S.Solve(m);print(n,s,"constraints",c,S.StatusName(r),S.ObjectiveValue(),S.BestObjectiveBound(),flush=True)
