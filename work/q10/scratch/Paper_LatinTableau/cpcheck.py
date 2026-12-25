import sys
from ortools.sat.python import cp_model
from search import *
def cps(r,w,cl=None):
    cl=cl or clusters(cds(r,w)); p=len(r); cells=[(i,j) for i in range(p) for j in range(p-i)]
    m=cp_model.CpModel(); G=range(len(cl))
    Y={(g,i,j):m.NewIntVar(0,r[i]*w[j],'') for g in G for i,j in cells}
    for i,j in cells: m.Add(sum(Y[g,i,j] for g in G)==r[i]*w[j])
    for g,(n,s) in enumerate(cl):
        m.Add(sum(Y[g,i,j] for i,j in cells)==s)
        for i in range(p):
            m.Add(sum(Y[g,i,j] for j in range(p-i))<=n*r[i]); m.Add(sum(Y[g,j,i] for j in range(p-i))<=n*w[i])
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=100
    st=s.Solve(m); return s.StatusName(st), {k:s.Value(v) for k,v in Y.items()} if st in(2,4) else None
if __name__=='__main__':
    r,w=[1,4,1,12],[12,2,4,1]; print(clusters(cds(r,w)),cps(r,w)); print(test(r,w))
