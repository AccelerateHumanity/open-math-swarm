"""Depth-one search. Core = pre-terminals u with terminal sets A[u] (|A|>=2) and no other out-edges.
Sources = k-subsets N of the core (not pre-terminals). Then v=N is in L(S) iff #{u in N: A[u]&S} >= |S|."""
import sys,itertools,random,time
from ortools.sat.python import cp_model
def solve(k,A,tl=60,W=40,minimize=True,verbose=False):
    m=len(A);F=(1<<k)-1;Ss=list(range(1,F));pc=lambda x:bin(x).count('1')
    M=cp_model.CpModel();T=list(itertools.combinations(range(m),k))
    hit={(N,S):sum(1 for u in N if A[u]&S) for N in T for S in Ss}
    w={N:M.NewIntVar(0,W,'') for N in T};c=[M.NewIntVar(1,W*3,'') for _ in range(k)]
    C=lambda S:sum(c[i] for i in range(k) if S>>i&1)
    n=m+sum(w.values());M.Add(sum(c)==n)
    for S in Ss:
        M.Add(sum(1 for u in range(m) if A[u]&S)+sum(w[N] for N in T if hit[N,S]>=pc(S))>=C(S))
    B={}
    for p in range(m):
        for S in Ss:
            if A[p]&~S and A[p]&S:
                b=M.NewBoolVar('');B[p,S]=b
                M.Add(sum(1 for u in range(m) if u!=p and A[u]&S)+sum(w[N] for N in T if hit[N,S]-(p in N)>=pc(S))<=C(S)-1).OnlyEnforceIf(b)
        for t in range(k):
            if A[p]>>t&1: M.AddBoolOr([B[p,S] for S in Ss if (p,S) in B and not S>>t&1])
    if minimize: M.Minimize(n)
    s=cp_model.CpSolver();s.parameters.num_workers=2;s.parameters.max_time_in_seconds=tl
    r=s.Solve(M);nm=s.StatusName(r)
    if nm in('OPTIMAL','FEASIBLE'):
        return nm,sum(s.Value(x) for x in c),[s.Value(x) for x in c],{N:s.Value(w[N]) for N in T if s.Value(w[N])}
    return (nm,)
if __name__=='__main__':
    def E(s): return [sum(1<<int(x) for x in e) for e in s.split()]
    for k,s,tl in [(4,'01 01 12 12 23 23 30 30',60),(4,'01 01 02 02 03 03 12 12 13 13 23 23',200),
                (5,'01 01 12 12 23 23 34 34 40 40',150),(6,'01 01 12 12 23 23 34 34 45 45 50 50',100)]:
        if k==6: continue
        print(k,s,solve(k,E(s),tl),flush=True)
