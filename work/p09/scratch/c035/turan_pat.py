# Integer weights f on triples (f = w-k), every 4-set has sum <= S.  Blow-up patterns on m equal classes,
# class triples f(a,a,a), f(a,a,b), f(a,b,c); a class may instead be 'recursive' (copy of whole pattern, density rho).
import sys, itertools as I
from ortools.sat.python import cp_model
S=int(sys.argv[1]); m=int(sys.argv[2]); rho=float(sys.argv[3]); lo=int(sys.argv[4]); hi=int(sys.argv[5]); T=float(sys.argv[6])
M=cp_model.CpModel()
f={t:M.NewIntVar(lo,hi,str(t)) for t in I.combinations_with_replacement(range(m),3)}
rec=[M.NewBoolVar(f'r{a}') for a in range(m)]
g=lambda *t:f[tuple(sorted(t))]
for q in I.combinations_with_replacement(range(m),4):
    tr=[tuple(q[:i]+q[i+1:]) for i in range(4)]
    e=sum(f[t] for t in tr)
    s=set(q)
    if len(s)==1: M.Add(4*f[(q[0],)*3]<=S).OnlyEnforceIf(rec[q[0]].Not())
    else: M.Add(e<=S)   # for recursive classes f(aaa) is the max value inside
for a in range(m): M.Add(f[(a,a,a)]==hi).OnlyEnforceIf(rec[a])
K=10**6; obj=[]
for a in range(m):
    z=M.NewIntVar(lo*K,hi*K,f'z{a}')
    M.Add(z==int(rho*K)).OnlyEnforceIf(rec[a]); M.Add(z==K*f[(a,a,a)]).OnlyEnforceIf(rec[a].Not()); obj.append(z)
for t in f:
    if len(set(t))==2: obj.append(3*K*f[t])
    if len(set(t))==3: obj.append(6*K*f[t])
M.Maximize(sum(obj))
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=T; s.parameters.num_workers=3
r=s.Solve(M)
R=sum(s.Value(x) for x in rec)
tot=s.ObjectiveValue()/K-rho*R
print(S,m,rho,s.StatusName(r),'avg with rho',s.ObjectiveValue()/K/m**3,'fixed point',tot/(m**3-R),'bound',s.BestObjectiveBound()/K/m**3)
print('rec',[s.Value(x) for x in rec],{''.join(map(str,t)):s.Value(v) for t,v in f.items() if s.Value(v)!=0})
