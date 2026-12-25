# perfect sets of density 32/81 in K_3^{tensor n}, n=5: degree 5, 96 points; every full-support line meets F in 1 or 2 points
import itertools,sys
from ortools.sat.python import cp_model
def run(n,m,d,T):
    V=list(itertools.product(range(3),repeat=n)); M=cp_model.CpModel(); X={v:M.NewBoolVar(str(v)) for v in V}
    M.Add(sum(X.values())==m); seen=set()
    for v in V:
        for p in itertools.product((1,2),repeat=n):
            a=tuple((x+y)%3 for x,y in zip(v,p)); b=tuple((x+2*y)%3 for x,y in zip(v,p)); k=frozenset((v,a,b))
            if k in seen: continue
            seen.add(k); L=[X[u] for u in k]; M.AddBoolOr(L); M.AddBoolOr([l.Not() for l in L])
        M.Add(sum(X[tuple((x+y)%3 for x,y in zip(v,p))] for p in itertools.product((1,2),repeat=n))==d).OnlyEnforceIf(X[v])
    for i in range(n): # sort slice sizes by value permutation
        s=[sum(X[v] for v in V if v[i]==c) for c in range(3)]; M.Add(s[0]>=s[1]);M.Add(s[1]>=s[2])
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=T; S.parameters.num_workers=3
    r=S.Solve(M); print("n",n,"m",m,"d",d,S.StatusName(r),round(S.WallTime(),1),flush=True)
    if r in(2,4): print([''.join(map(str,v)) for v in V if S.Value(X[v])])
run(3,12,2,60); run(4,48,7,200); run(4,36,4,100); run(5,96,5,900)
