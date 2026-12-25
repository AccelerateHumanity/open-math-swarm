import sys
from math import comb
from ortools.sat.python import cp_model
n=int(sys.argv[1]); tl=float(sys.argv[2]) if len(sys.argv)>2 else 600
N=1<<n; pc=[bin(a).count('1') for a in range(N)]
m=cp_model.CpModel()
x=[m.NewBoolVar(f"x{a}") for a in range(N)]
m.Add(x[0]==0)
for a in range(N):
    for b in range(a+1,N):
        if a&b==0: m.AddBoolOr([x[a].Not(),x[b].Not()])
for a in range(1,N):
    subs=[]; s=(a-1)&a
    while True:
        if s!=a and s: subs.append(x[s])
        if s==0: break
        s=(s-1)&a
    if len(subs)>pc[a]:
        m.Add(sum(subs)<=pc[a]).OnlyEnforceIf(x[a])
k=n//2
pred = comb(2*k,k)//2+comb(2*k,k+1)+comb(2*k-1,k+2) if n%2==0 else comb(n,(n+1)//2)+comb(n,(n+3)//2)
m.Maximize(sum(x))
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=3
r=s.Solve(m)
print("n",n,"pred",pred,"status",s.StatusName(r),"obj",s.ObjectiveValue(),"bound",s.BestObjectiveBound())
F=[a for a in range(N) if s.Value(x[a])]
print("layer counts",[sum(1 for a in F if pc[a]==i) for i in range(n+1)])
print([sorted(i+1 for i in range(n) if a>>i&1) for a in F if pc[a]<=n//2 or pc[a]>=n//2+3])
