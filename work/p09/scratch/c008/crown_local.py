# local test for the crown conjecture: base edge e, vertex degrees d_i; is a crown-free neighbourhood realisable?
# (only triples of the r classes are tested; for all bases e with sum 1/d_i < (r-1)/r)
import itertools,sys,time
from fractions import Fraction as Fr
from ortools.sat.python import cp_model
def local(r,ds,tl):
    cl=[[(i,a) for a in range(d-1)] for i,d in enumerate(ds)]
    M=cp_model.CpModel();cov={};el={}
    for k in range(2,r+1):
        for I in itertools.combinations(range(r),k):
            for b in itertools.product(*[cl[i] for i in I]):
                x=M.NewBoolVar('')
                for p in itertools.combinations(b,2):cov.setdefault(p,[]).append(x)
                for e in b:el.setdefault(e,[]).append(x)
    for p,L in cov.items():M.Add(sum(L)<=1)
    for e,L in el.items():M.Add(sum(L)<=r-1)
    for I in itertools.combinations(range(r),3):
        for a,b,c in itertools.product(*[cl[i] for i in I]):M.AddBoolOr(cov[a,b]+cov[a,c]+cov[b,c])
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=tl;S.parameters.num_workers=2
    return S.StatusName(S.Solve(M))
