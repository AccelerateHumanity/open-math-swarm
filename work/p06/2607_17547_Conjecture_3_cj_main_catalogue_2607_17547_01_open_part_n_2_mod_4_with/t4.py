from trans2 import *
def cover(n0,m0,t,p1,a,slack,T=10):
    al=cells(n0,m0,t,p1,a)
    if al is None: return None
    N=n0+4*m0;mx=rowmax(n0,m0)
    m=cp_model.CpModel();x={(r,c,s):m.NewBoolVar('') for (r,c),(d,s) in al.items() if d>=mx[r]-slack}
    for k in range(3):
        for i in range(N): m.AddAtMostOne(v for q,v in x.items() if q[k]==i)
    m.Maximize(sum(x.values()));s=cp_model.CpSolver();s.parameters.max_time_in_seconds=T;s.parameters.num_workers=4
    s.Solve(m);return int(s.ObjectiveValue()),int(s.BestObjectiveBound())
for sl in(1,9):
    print(sl,[(p1,cover(28,0,0,p1,0,sl)) for p1 in range(0,15)],flush=True)
