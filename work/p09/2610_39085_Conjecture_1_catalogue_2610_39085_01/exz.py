# ex_Z(n,S): max sum of integer f on triples of [n], values in [lo,hi], all 4-sums <= S
import sys, itertools as I
from ortools.sat.python import cp_model
from math import comb
S,lo,hi=map(int,sys.argv[1:4])
for n in range(5,10):
    M=cp_model.CpModel(); f={t:M.NewIntVar(lo,hi,'') for t in I.combinations(range(n),3)}
    for q in I.combinations(range(n),4): M.Add(sum(f[t] for t in I.combinations(q,3))<=S)
    M.Maximize(sum(f.values())); s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=60; s.parameters.num_workers=2
    r=s.Solve(M); print(S,lo,hi,n,s.StatusName(r),s.ObjectiveValue(),s.BestObjectiveBound(),s.ObjectiveValue()/comb(n,3),flush=True)
