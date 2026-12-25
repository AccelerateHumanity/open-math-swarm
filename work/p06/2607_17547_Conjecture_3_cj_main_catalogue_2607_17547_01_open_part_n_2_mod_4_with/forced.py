from joint import *
import collections
def opts(n0,p,miss,k=25):
    # possible cells: probe each head-row cell
    al=cells(n0,0,0,p,0);mx=rowmax(n0,0);sp=specials(n0);mr=sp[miss][0]
    m=cp_model.CpModel()
    x={(r,c,s):m.NewBoolVar('') for (r,c),(d,s) in al.items() if (r,c)!=sp[miss] and d>=mx[r]-(r==mr)}
    for kk in range(3):
        for i in range(n0): m.AddExactlyOne(v for q,v in x.items() if q[kk]==i)
    seen=set()
    while True:
        m.Maximize(sum(v for q,v in x.items() if q[:2] not in seen))
        s=cp_model.CpSolver();s.parameters.max_time_in_seconds=20;s.parameters.num_workers=2
        if s.Solve(m) not in(2,4) or s.ObjectiveValue()<.5: break
        seen|={q[:2] for q,v in x.items() if s.Value(v)}
    d=collections.defaultdict(list)
    for r,c in sorted(seen): d[r].append(c)
    return d
import sys
for n0 in (28,30):
    for nm,ws,P in CAND[n0][:2]:
        fam.CFG[n0]=list(zip(nm,ws));fam.HEAD[n0]=fam.head(n0);print(n0,nm,ws,specials(n0))
        for miss in range(3):
            for p in P[miss]:
                d=opts(n0,p,miss);print(miss,p,{r:v if len(v)<6 else len(v) for r,v in d.items()},flush=True)
