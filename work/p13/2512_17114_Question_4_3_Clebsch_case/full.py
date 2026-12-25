# full CDM test for an integer weight vector: integer m on all edge types incl. loops xx
from star import *
def full(c,tl=60,real=False,minp=True):
    N=1
    m=cp_model.CpModel(); W=[x for x in V if c[x]>0]
    T=[(x,y) for x in W for y in W if (x<y and not adj(x,y)) or (x==y and c[x]>=2)]
    mv={p:m.NewIntVar(0,min(c[p[0]],c[p[1]]),'') for p in T}; u={p:m.NewBoolVar('') for p in T}
    sat={x:m.NewBoolVar('') for x in W}
    for p in T: m.Add(mv[p]>=1).OnlyEnforceIf(u[p]); m.Add(mv[p]==0).OnlyEnforceIf(u[p].Not())
    for x in W:
        s=sum(mv[p]*((p[0]==x)+(p[1]==x)) for p in T if x in p) if any(x in p for p in T) else 0
        m.Add(s<=c[x]); m.Add(s==c[x]).OnlyEnforceIf(sat[x])
    for p in T:
        for z in W:
            if adj(z,p[0]) and adj(z,p[1]): m.AddImplication(u[p],sat[z])
        for q in T:
            if p<q and all(adj(a,b) for a in p for b in q): m.AddBoolOr([u[p].Not(),u[q].Not()])
    m.AddBoolOr(list(u.values()))
    if minp: m.Minimize(sum(u.values()))
    s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=tl
    r=s.Solve(m)
    if r==cp_model.INFEASIBLE: return None
    if r==cp_model.UNKNOWN: return 'unknown'
    return {p:s.Value(mv[p]) for p in T if s.Value(mv[p])}
if __name__=='__main__':
    c=[30, 28, 21, 0, 6, 0, 29, 0, 0, 5, 0, 0, 0, 0, 26, 0]
    print(full(c)); print(full([2*x for x in c]))
    W=[x for x in V if c[x]]; print([(x,y) for x in W for y in W if x<y and adj(x,y)])
