import itertools, sys
from math import comb
from ortools.sat.python import cp_model
def solve(n,t,k,tl=300):
    m=cp_model.CpModel()
    sets=[s for s in range(1<<n) if bin(s).count('1')>=t]
    x={s:m.NewBoolVar(str(s)) for s in sets}
    for a,b in itertools.combinations(sets,2):
        if bin(a&b).count('1')<t: m.AddBoolOr([x[a].Not(),x[b].Not()])
    # chains of length k+1: enforce via longest chain variables: L[s]=length of longest chain ending at s in F <= k
    # use integer h[s] in 1..k with h[s]>=h[sub]+1 if both chosen
    h={s:m.NewIntVar(1,k,'h'+str(s)) for s in sets}
    for s in sets:
        # covering pairs suffice? need for all subsets: chain through non-members; use all proper subsets
        sub=(s-1)&s
        while sub>0 or False:
            if sub in x:
                m.Add(h[s]>=h[sub]+1).OnlyEnforceIf([x[s],x[sub]])
            sub=(sub-1)&s
            if sub==0: break
    m.Maximize(sum(x.values()))
    sol=cp_model.CpSolver(); sol.parameters.max_time_in_seconds=tl; sol.parameters.num_workers=1
    r=sol.Solve(m)
    return sol.ObjectiveValue(), sol.BestObjectiveBound(), sol.StatusName(r)
for n in range(int(sys.argv[2]),int(sys.argv[1])+1):
  for t in range(1,n):
    if (n+t)%2: continue
    for k in range(2,4):
      bound=sum(comb(n,(n+t)//2+i) for i in range(k) if (n+t)//2+i<=n)
      if bound==sum(comb(n,j) for j in range((n+t)//2,n+1)): continue
      v,bd,st=solve(n,t,k)
      print(n,t,k,"conj",bound,"opt",v,bd,st,flush=True)
