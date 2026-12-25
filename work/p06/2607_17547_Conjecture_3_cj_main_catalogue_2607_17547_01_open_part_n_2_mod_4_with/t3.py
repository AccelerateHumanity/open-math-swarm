from trans import *
# relaxations: maximise covered rows
for n0 in(28,30):
  for relax in (0,1):
    out=[]
    for p1 in range(2,20):
        for a in(0,1):
            al=cells(n0,p1,p1+n0//2,a)
            if al is None: out.append((p1,a,'none'));continue
            h=len(HEAD[n0]);mx=[max(delta(n0,2,q,b) for b in range(n0+8)) for q in range(h)]+[0]*(n0-h)
            m=cp_model.CpModel();x={}
            for (r,c),(d,s) in al.items():
                if relax or d>=mx[r]-1: x[r,c,s]=m.NewBoolVar('')
            for k in range(3):
                for i in range(n0): m.AddAtMostOne(v for t,v in x.items() if t[k]==i)
            m.Maximize(sum(x.values()))
            s=cp_model.CpSolver();s.parameters.max_time_in_seconds=10;s.parameters.num_workers=4
            s.Solve(m);out.append((p1,a,len(al),int(s.ObjectiveValue()),int(s.BestObjectiveBound())))
    print(n0,relax,out,flush=True)
