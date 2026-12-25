# alternate: ILP for f with fixed class weights, then numeric optimisation of the weights
import sys, itertools as I, random, math
from ortools.sat.python import cp_model
S,m,lo,hi=map(int,sys.argv[1:5]); rho=float(sys.argv[5]); T=float(sys.argv[6]); random.seed(int(sys.argv[7]))
import time
def ilp(x,rho):
    M=cp_model.CpModel()
    f={t:M.NewIntVar(lo,hi,str(t)) for t in I.combinations_with_replacement(range(m),3)}
    rec=[M.NewBoolVar(f'r{a}') for a in range(m)]
    for q in I.combinations_with_replacement(range(m),4):
        if len(set(q))==1: M.Add(4*f[(q[0],)*3]<=S).OnlyEnforceIf(rec[q[0]].Not())
        else: M.Add(sum(f[tuple(q[:i]+q[i+1:])] for i in range(4))<=S)
    obj=[];K=10**6
    for a in range(m):
        M.Add(f[(a,a,a)]==hi).OnlyEnforceIf(rec[a])
        c=int(K*x[a]**3); z=M.NewIntVar(-10**8,10**8,'')
        M.Add(z==int(c*rho)).OnlyEnforceIf(rec[a]); M.Add(z==c*f[(a,a,a)]).OnlyEnforceIf(rec[a].Not()); obj.append(z)
    for t in f:
        k=len(set(t))
        if k>1: obj.append(int(K*(3 if k==2 else 6)*x[t[0]]*x[t[1]]*x[t[2]])*f[t])
    M.Maximize(sum(obj)); s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=15; s.parameters.num_workers=2
    s.Solve(M)
    return {t:s.Value(v) for t,v in f.items()},[s.Value(r) for r in rec]
def val(f,rec,x):
    tot=0;den=1
    for t,v in f.items():
        k=len(set(t))
        if k==1 and rec[t[0]]: den-=x[t[0]]**3
        else: tot+={1:1,2:3,3:6}[k]*v*x[t[0]]*x[t[1]]*x[t[2]]
    return tot/den if den>1e-9 else -9
def opt(f,rec,x):
    x=x[:];v=val(f,rec,x);st=.1
    while st>1e-5:
        imp=False
        for a in range(m):
            for b in range(m):
                if a!=b and x[a]>0:
                    d=min(st,x[a]);y=x[:];y[a]-=d;y[b]+=d;w=val(f,rec,y)
                    if w>v+1e-12:x,v,imp=y,w,True
        if not imp: st/=2
    return x,v
best=-9;t0=time.time()
while time.time()-t0<T:
    x=[random.expovariate(1) for _ in range(m)];s=sum(x);x=[a/s for a in x];last=-9
    while 1:
        f,rec=ilp(x,max(rho,best)); x,v=opt(f,rec,x)
        if v<=last+1e-9:break
        last=v
        if v>best+1e-7:
            best=v;print(S,m,lo,hi,round(v,6),[round(a,4) for a in x],'rec',rec,{''.join(map(str,t)):c for t,c in f.items() if c and (len(set(t))>1 or not rec[t[0]])},flush=True)
