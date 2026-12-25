# search rows 0..q-1 (to be placed at 8..) : Delta table on n columns, far columns parity-periodic,
# sum of row maxima = S, one row with a unique max cell whose other entries are <= max-1
import sys
from ortools.sat.python import cp_model
q=int(sys.argv[1]);S=int(sys.argv[2]);n=30;W=int(sys.argv[3]) if len(sys.argv)>3 else 18
T=int(sys.argv[4]) if len(sys.argv)>4 else 600
m=cp_model.CpModel()
R=range(-3,4)
x={(a,b,d):m.NewBoolVar('') for a in range(q) for b in range(n) for d in R if 0<=a+d<q}
g=lambda a,b,d:x.get((a,b,d),0)
for a in range(q):
    for b in range(n):
        m.AddExactlyOne(g(a,b,d) for d in R if 0<=a+d<q)
        m.AddExactlyOne(g(a+d,b,-d) for d in R if 0<=a+d<q)
    for s in range(n): m.AddExactlyOne(g(a,(s-d)%n,d) for d in R if 0<=a+d<q)
    # periodic: columns W..n-1 and column 0
    for b in range(W,n-2):
        for d in R:
            if 0<=a+d<q: m.Add(g(a,b,d)==g(a,b+2,d))
M=[m.NewIntVar(0,3,'') for a in range(q)];N=[m.NewIntVar(-3,0,'') for a in range(q)]
for a in range(q):
    vs=[sum(d*g(a,b,d) for d in R if 0<=a+d<q) for b in range(n)]
    m.AddMaxEquality(M[a],vs);m.AddMinEquality(N[a],vs)
m.Add(sum(M)==S);m.Add(sum(N)>=-int(sys.argv[5]))
# special row: Mval mu at exactly one cell, all others <=mu-1
sp=[m.NewBoolVar('') for a in range(q)];m.AddExactlyOne(sp)
for a in range(q):
    for mu in (1,2,3):
        if a+mu>=q: continue
        t=m.NewBoolVar('')
        m.Add(M[a]==mu).OnlyEnforceIf(t);m.Add(M[a]!=mu).OnlyEnforceIf(t.Not())
        m.Add(sum(g(a,b,mu) for b in range(n))==1).OnlyEnforceIf([sp[a],t])
    m.Add(M[a]>=1).OnlyEnforceIf(sp[a])
for a in range(q):
    for mu in (1,2,3):
        if a+mu>=q: continue
        t=m.NewBoolVar('');m.Add(M[a]!=mu).OnlyEnforceIf(t.Not());m.Add(M[a]==mu).OnlyEnforceIf(t);m.Add(sum(g(a,b,mu) for b in range(n))>=2).OnlyEnforceIf([t,sp[a].Not()])
m.Minimize(sum(v for (a,b,d),v in x.items() if d!=0))
s=cp_model.CpSolver();s.parameters.max_time_in_seconds=T;s.parameters.num_workers=2
r=s.Solve(m);print(q,S,s.StatusName(r),s.WallTime())
if r in(2,4):
    for a in range(q): print([next(d for d in R if 0<=a+d<q and s.Value(g(a,b,d))) for b in range(n)],s.Value(M[a]),s.Value(sp[a]))
