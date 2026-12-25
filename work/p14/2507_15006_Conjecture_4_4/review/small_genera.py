"""Independent CP-SAT model, F arbitrary: leaf of genus g with type >= bound(g)+1.
Necessary: t<=m-1, F>=2m-1, F+t<=2g (proved in the write-up, Theorem 2). Hits are rechecked by brute force."""
import sys,time
GS=[int(a) for a in sys.argv[1:]]
from ortools.sat.python import cp_model
from proof_check import inv,bound
def solve(g,m,F,T,tl=60):
    M=cp_model.CpModel(); N=F+m
    x=[M.NewBoolVar(f"x{i}") for i in range(N+1)]
    for i in range(N+1):
        if i==0 or i==m or i>F: M.Add(x[i]==1)
        elif i<m or i==F: M.Add(x[i]==0)
    M.Add(sum(x[:F+1])==F+1-g)
    for a in range(m,F+1):
        for b in range(a,F+1-a): M.AddBoolOr([x[a].Not(),x[b].Not(),x[a+b]])
    for y in range(F+1,N+1):
        z=[]
        for a in range(m,y//2+1):
            if y-a<m: continue
            v=M.NewBoolVar(""); M.AddImplication(v,x[a]); M.AddImplication(v,x[y-a]); z.append(v)
        M.AddBoolOr(z)
    p=[None]+[M.NewBoolVar(f"p{i}") for i in range(1,F+1)]
    for i in range(1,F+1):
        M.AddImplication(p[i],x[i].Not())
        for s in range(m,F-i+1): M.AddBoolOr([p[i].Not(),x[s].Not(),x[i+s]])
    M.Add(sum(p[1:])>=T)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=1
    r=S.Solve(M)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE): return {i for i in range(F+1) if S.Value(x[i])}
    return None if r==cp_model.INFEASIBLE else "?"
for g in GS:
    T=bound(g)+1; hit=None; unk=[]; c=0; t0=time.time()
    for m in range(T+1,g+2):
        for F in range(2*m-1,2*g-T+1):
            r=solve(g,m,F,T); c+=1
            if r=="?": unk.append((m,F))
            elif r is not None:
                v=inv(r,F+1); assert v['g']==g and v['F']==F and v['leaf'] and v['t']>=T
                hit=(m,F,sorted(r),v['t']); break
        if hit: break
    print(g,"bound",T-1,"HIT m,F,L,t" if hit else "none; undecided:",hit or unk,"cases",c,round(time.time()-t0,1),flush=True)
