# fractional packing of P^(m) cliques in complete r-graph on [n]
import sys
from math import comb
from itertools import combinations
from matroid_test import cliques
from ortools.linear_solver import pywraplp
for a in sys.argv[1:]:
    n,r,m,P=a.split(',');n,r,m=int(n),int(r),int(m)
    s=pywraplp.Solver.CreateSolver('GLOP')
    S={e:s.Constraint(0,1) for e in combinations(range(n),r)}
    o=s.Objective();o.SetMaximization()
    for C in cliques(n,r,m,P):
        v=s.NumVar(0,1,'');o.SetCoefficient(v,1)
        for e in C:S[e].SetCoefficient(v,1)
    s.Solve();print(a,"LP",round(o.Value(),5),"target",comb(n-r*(m-1),r),flush=True)
