import sys,itertools
from ortools.sat.python import cp_model
def parts(s,b):
    # set partitions of list s into exactly b blocks
    if not s:
        if b==0: yield []
        return
    x=s[0]
    for p in parts(s[1:],b):
        for i in range(len(p)):
            yield p[:i]+[[x]+p[i]]+p[i+1:]
    for p in parts(s[1:],b-1):
        yield [[x]]+p
def S2(n,k):
    from functools import lru_cache
    @lru_cache(None)
    def f(n,k):
        if n==k: return 1
        if k==0: return 0
        return k*f(n-1,k)+f(n-1,k-1)
    return f(n,k)
for k,n in [(2,4),(2,5),(2,6),(2,7),(3,6),(3,7),(4,8)]:
    P=list(parts(list(range(n+1)),n+1-k))
    E=[frozenset(frozenset(q) for b in p for q in itertools.combinations(b,2)) for p in P]
    N=len(P); M=cp_model.CpModel(); x=[M.NewBoolVar('') for _ in range(N)]
    cnt=0
    for i in range(N):
        for j in range(i+1,N):
            if not (E[i]&E[j]): M.AddBoolOr([x[i].Not(),x[j].Not()]);cnt+=1
    M.Maximize(sum(x)); s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=400; s.parameters.num_workers=1
    r=s.Solve(M)
    print(k,n,"flats",N,"conj bound",S2(n,n+1-k),"max",s.ObjectiveValue(),"bound",s.BestObjectiveBound(),s.StatusName(r),flush=True)
