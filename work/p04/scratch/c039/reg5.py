# max sum d+^2 of Reg5-free digraphs, CP-SAT
import sys,itertools
from ortools.sat.python import cp_model
m=int(sys.argv[1])
M=cp_model.CpModel();V=range(m)
x={(i,j):M.NewBoolVar('') for i in V for j in V if i!=j}
seen=set()
for S in itertools.combinations(V,5):
    for p in itertools.permutations(S):
        A=frozenset((p[i],p[(i+k)%5]) for i in range(5) for k in (1,2))
        if A in seen: continue
        seen.add(A); M.AddBoolOr([x[a].Not() for a in A])
sq=[]
for i in V:
    d=M.NewIntVar(0,m-1,'');M.Add(d==sum(x[i,j] for j in V if j!=i));
    q=M.NewIntVar(0,(m-1)**2,'');M.AddAllowedAssignments([d,q],[(k,k*k) for k in range(m)]);sq.append((d,q))
for i in range(m-1): M.Add(sq[i][0]>=sq[i+1][0])
sz=[m//4+(i<m%4) for i in range(4)]
T=sum(s*(m-s)**2 for s in sz)
M.Add(sum(q for d,q in sq)>=T+1)
s=cp_model.CpSolver();s.parameters.max_time_in_seconds=float(sys.argv[2]);s.parameters.num_workers=4
r=s.Solve(M);print(m,"T4",T,"exceed?",s.StatusName(r),s.WallTime())
if r in(2,4): print([ [int(s.Value(x[i,j])) if i!=j else 0 for j in V] for i in V])
