# labelings of C(m,n), m+n=4k, shared label k, closest to the zigzag cycle i ~ i+2k-1, i+2k
import sys
from ortools.sat.python import cp_model
def solve(k,m,t=60):
    N=4*k-1; M=cp_model.CpModel(); arcs=[]; E={}
    y={v:M.NewBoolVar('') for v in range(1,N+1) if v!=k}
    node=lambda v:0 if v==k else v
    for u in range(1,N+1):
        for v in range(u+1,N+1):
            if 2*k<=u+v<=6*k-1:
                a=M.NewBoolVar('');b=M.NewBoolVar('')
                arcs+=[(node(u),node(v),a),(node(v),node(u),b)]
                E[u,v]=(a,b)
                if u!=k and v!=k:
                    M.Add(y[u]==y[v]).OnlyEnforceIf(a);M.Add(y[u]==y[v]).OnlyEnforceIf(b)
    # node ids must be used: relabel k as depot 0, id k self loop free
    M.AddMultipleCircuit([(a if a<k else a-1 if a else 0,b if b<k else b-1 if b else 0,l) if 1 else 0 for a,b,l in arcs])
    for s in range(2*k,6*k): M.Add(sum(a+b for (u,v),(a,b) in E.items() if u+v==s)==1)
    M.Add(sum(y.values())==m-1)
    # out-arcs of depot: one on each side
    out=[(l,b) for a,b,l in arcs if a==0]; inn=[(l,a) for a,b,l in arcs if b==0]
    for S in (out,inn):
        M.Add(sum(l for l,_ in S)==2)
        z=[]
        for l,v in S:
            w=M.NewBoolVar('');M.Add(w<=l);M.Add(w<=y[v]);M.Add(w>=l+y[v]-1);z.append(w)
        M.Add(sum(z)==1)
    zig={(i,i+2*k-1) for i in range(1,2*k+1)}|{(i,i+2*k) for i in range(1,2*k)}
    zig={e for e in zig if e[1]<=N}|{(2*k,N)}
    M.Maximize(sum(E[e][0]+E[e][1] for e in zig if e in E))
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=t;S.parameters.num_workers=3
    r=S.Solve(M)
    if r not in(2,4):return None
    adj={v:[] for v in range(1,N+1)}
    for (u,v),(a,b) in E.items():
        if S.Value(a)+S.Value(b): adj[u].append(v);adj[v].append(u)
    res=[]
    used=set()
    for s in adj[k]:
        if s in used: continue
        p=[k,s]
        while p[-1]!=k:
            q=[w for w in adj[p[-1]] if w!=p[-2]] ; p.append(q[0])
        used|=set(p);res.append(p)
    return r==4,4*k-S.ObjectiveValue(),res
if __name__=="__main__":
    for k in map(int,sys.argv[2:]):
        for m in range(3,2*k+1):
            r=solve(k,m,float(sys.argv[1]))
            print(k,m,r and (r[0],r[1],*r[2]),flush=True)
