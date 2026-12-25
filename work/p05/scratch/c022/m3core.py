# M_3(n): best family invariant under Sym([n]\core), core size k; exact optimum for given n
import sys
from itertools import combinations
from math import comb
from ortools.sat.python import cp_model
def solve(k,n,tl):
    m=cp_model.CpModel(); T=[frozenset(c) for s in range(min(k,4)+1) for c in combinations(range(k),s)]
    y={t:m.NewBoolVar('') for t in T}; w=n-k; memo={}
    for A in T:
        b=4-len(A); opts=[]
        for s in range(len(A)+1):
            for Ap in combinations(sorted(A),s):
                Ap=frozenset(Ap)
                for j in range(b+1):
                    U=frozenset(t for t in T if t&A==Ap and len(t)<=4-j and (4-j-len(t))<=w-b)
                    if U not in memo:
                        z=m.NewBoolVar(''); memo[U]=z
                        for t in U: m.AddImplication(z,y[t].Not())
                    opts.append(memo[U])
        if b<=w: m.AddBoolOr(opts+[y[A].Not()])
    m.Maximize(sum(y[t]*comb(w,4-len(t)) for t in T))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=2
    r=s.Solve(m); v=int(s.ObjectiveValue())
    print(f"k={k} n={n} {s.StatusName(r)} best={v} star+{v-comb(n-1,3)} (conj star+{n-3}) ub={s.BestObjectiveBound()}",[tuple(sorted(t)) for t in T if s.Value(y[t])] if k<=5 else '',flush=True)
for k,n,tl in [(4,30,30),(5,30,60),(6,30,120),(6,12,60),(7,30,200),(7,13,100)]: solve(k,n,tl)
