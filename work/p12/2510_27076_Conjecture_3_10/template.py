# template search: dense class pairs H, sparse class pairs S on p x p classes; every dense pair (a,b)
# needs K sparse pairs forming (with (a,b)) an I_{K+1} w.r.t. H, sparse part induced. want |H| > (p-K)^2
import sys
from ortools.sat.python import cp_model
p,K,ordered,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
P=range(p);m=cp_model.CpModel()
H=[[m.NewBoolVar(f"H{i}_{j}") for j in P] for i in P];S=[[m.NewBoolVar(f"S{i}_{j}") for j in P] for i in P]
for i in P:
  for j in P: m.AddBoolOr(H[i][j].Not(),S[i][j].Not())
  m.Add(sum(H[i])<=p-K); m.Add(sum(H[j][i] for j in P)<=p-K)
for a in P:
 for b in P:
  h=H[a][b]
  M={}
  for i in P:
   for j in P:
    if i!=a and j!=b and (not ordered or (i<a)==(j<b)): M[i,j]=m.NewBoolVar("")
  u=[m.NewBoolVar("") for _ in P];v=[m.NewBoolVar("") for _ in P]
  for i in P:
    m.Add(sum(M[i,j] for j in P if (i,j) in M)==u[i]); m.Add(sum(M[j,i] for j in P if (j,i) in M)==v[i])
    m.AddImplication(u[i],H[i][b].Not()); m.AddImplication(v[i],H[a][i].Not())
  m.Add(sum(u)==K).OnlyEnforceIf(h); m.Add(sum(u)==0).OnlyEnforceIf(h.Not())
  for i in P:
   for j in P:
    m.AddBoolOr(u[i].Not(),v[j].Not(),H[i][j].Not())
    if (i,j) in M:
      m.AddImplication(M[i,j],S[i][j]); m.AddBoolOr(u[i].Not(),v[j].Not(),S[i][j].Not(),M[i,j])
      if ordered:
        for jj in P:
          if jj<j:
            for ii in range(i+1,p):
              if (ii,jj) in M: m.AddBoolOr(M[i,j].Not(),M[ii,jj].Not())
    else: m.AddBoolOr(u[i].Not(),v[j].Not(),S[i][j].Not())
m.Maximize(sum(map(sum,H)))
s=cp_model.CpSolver();s.parameters.max_time_in_seconds=T;s.parameters.num_workers=4
r=s.Solve(m)
print(p,K,ordered,s.StatusName(r),s.ObjectiveValue() if r in(2,4) else None,s.BestObjectiveBound(),"need >",(p-K)**2)
if r in(2,4):
  for i in P: print("".join("#" if s.Value(H[i][j]) else "o" if s.Value(S[i][j]) else "." for j in P))
