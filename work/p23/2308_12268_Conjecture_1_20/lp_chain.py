# LP: max sum x_e, 0<=x<=1, sum over every P-chain C of x <= m-1. Compare with conjectured ex.
import sys
from math import comb
from itertools import combinations
import networkx as nx
from ortools.linear_solver import pywraplp
def rel(e,f,P):
    r=len(e)
    if not all((f[i]>e[i]) if P[i]=='+' else (f[i]<e[i]) for i in range(r)):return False
    return all(max(e[i],f[i])<min(e[i+1],f[i+1]) for i in range(r-1))
for a in sys.argv[1:]:
    n,r,m,P=a.split(',');n,r,m=int(n),int(r),int(m)
    S=list(combinations(range(n),r));g=nx.Graph();g.add_nodes_from(S)
    g.add_edges_from((e,f) for e in S for f in S if rel(e,f,P))
    s=pywraplp.Solver.CreateSolver('GLOP');X={e:s.NumVar(0,1,'') for e in S};s.Maximize(sum(X.values()));k=0
    for C in nx.find_cliques(g):
        if len(C)>=m:k+=1;s.Add(sum(X[e] for e in C)<=m-1)
    s.Solve();print(a,"LP",round(s.Objective().Value(),5),"conj",comb(n,r)-comb(max(0,n-r*(m-1)),r),"chains",k,flush=True)
