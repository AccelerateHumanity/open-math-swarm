# e(n,s) with F shifted up-set; s-partition constraints added lazily
import sys,time
from ortools.sat.python import cp_model
n=int(sys.argv[1]);s=int(sys.argv[2]);tl=float(sys.argv[3]);T0=time.time()
N=1<<n;FULL=N-1
cuts=[]
def build():
    m=cp_model.CpModel();x=[m.NewBoolVar("") for a in range(N)]
    for a in range(N):
        for j in range(n):
            if not a>>j&1: m.AddImplication(x[a],x[a|1<<j])
        for j in range(1,n):
            if a>>j&1 and not a>>(j-1)&1: m.AddImplication(x[a],x[a^(1<<j)^(1<<(j-1))])
    for B in cuts: m.AddBoolOr([x[b].Not() for b in B])
    m.Maximize(sum(x));return m,x
def find_parts(F,lim=2000):
    # find partitions of [n] into s members of F (F up-set so partitions suffice)
    out=[];Fs=F
    def rec(rem,k,acc):
        if len(out)>=lim:return
        if k==1:
            if rem in Fs: out.append(acc+[rem])
            return
        low=rem&-rem  # block containing lowest remaining element
        sub=rem
        while sub:
            if sub&low and sub in Fs and sub!=rem: rec(rem^sub,k-1,acc+[sub])
            sub=(sub-1)&rem
    rec(FULL,s,[]);return out
best=None;hint=None
while True:
    m,x=build()
    if hint:
        for a in range(N): m.AddHint(x[a],hint[a])
    S=cp_model.CpSolver();S.parameters.num_workers=2;S.parameters.max_time_in_seconds=max(30,tl-(time.time()-T0))
    r=S.Solve(m);st=S.StatusName(r)
    F=set(a for a in range(N) if S.Value(x[a]));P=find_parts(F)
    print(round(time.time()-T0),st,len(F),S.BestObjectiveBound(),"cuts",len(cuts),"new",len(P),flush=True)
    if not P:
        print("RESULT",st,len(F),"(optimal over shifted up-sets)" if st=="OPTIMAL" else "",flush=True);break
    cuts+=P;hint=[1 if a in F else 0 for a in range(N)]
    if time.time()-T0>tl: print("timeout");break
