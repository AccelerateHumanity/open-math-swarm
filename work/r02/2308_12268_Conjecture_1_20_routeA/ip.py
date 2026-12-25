# exact minimum hitting set via CP-SAT. args: r m n word timelimit  | sweep maxentries timelimit
import sys,time
from math import comb
from ortools.sat.python import cp_model
from lp2 import build
from lp import words
def solve(r,m,n,w,tl,workers=2):
    idx,A,b=build(r,m,n,w); T=comb(n-r*(m-1),r)
    M=cp_model.CpModel(); x=[M.NewBoolVar('') for _ in idx]
    for i in range(A.shape[0]):
        M.Add(sum(x[k] for k in A.indices[A.indptr[i]:A.indptr[i+1]])>=int(b[i]))
    # target: strictly better than the conjecture
    M.Add(sum(x)<=T-1)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=workers
    st=s.Solve(M); sol=None
    if st in(cp_model.OPTIMAL,cp_model.FEASIBLE): sol=[e for e,k in idx.items() if s.Value(x[k])]
    return s.StatusName(st),sol,T
if __name__=="__main__":
    if sys.argv[1]=="sweep":
        M=int(sys.argv[2]);tl=float(sys.argv[3]);cs=[]
        for r in range(3,8):
            for m in range(3,9):
                for d in range(2,30):
                    n=r*m+d; sz=sum(comb(n,r*c)*c for c in range(m,n//r+1))
                    if sz<=M: cs.append((sz,r,m,n))
        for s,r,m,n in sorted(cs):
            for w in words(r):
                t=time.time(); st,sol,T=solve(r,m,n,w,tl)
                print(r,m,n,''.join(map(str,w)),T,st if st!="INFEASIBLE" else "holds",sol or "",round(time.time()-t,1),flush=True)
    else:
        r,m,n=map(int,sys.argv[1:4]); w=tuple(map(int,sys.argv[4])); print(solve(r,m,n,w,float(sys.argv[5])))
