"""CP-SAT search for leaves with F=2m-1 of genus g and type > bound, for genera not covered by the family.
S subset of [1,n], n=m-1; L={0,m} u (m+S) u [2m,oo).  Every hit is re-verified by brute force from the definitions."""
import sys
from ortools.sat.python import cp_model
from verify import invariants,bound
def solve(g,m,tl):
    n=m-1; M=cp_model.CpModel(); s=[None]+[M.NewBoolVar(f"s{i}") for i in range(1,n+1)]; p=[None]+[M.NewBoolVar(f"p{i}") for i in range(1,n+1)]
    M.Add(s[n]==0); M.Add(sum(s[1:])==2*n-g)
    for i in range(1,n+1):
        M.AddImplication(p[i],s[i])
        for j in range(1,n+1-i): M.AddBoolOr([p[i].Not(),s[j].Not(),s[i+j]])
        prs=[]
        for a in range(1,i//2+1):
            z=M.NewBoolVar(""); M.AddImplication(z,s[a]); M.AddImplication(z,s[i-a]); prs.append(z)
        M.AddBoolOr([s[i]]+prs)
    M.Add(n-(2*n-g)+sum(p[1:])>=bound(g)+1)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=1
    r=S.Solve(M)
    if r in(cp_model.OPTIMAL,cp_model.FEASIBLE): return [i for i in range(1,n+1) if S.Value(s[i])]
    return "none" if r==cp_model.INFEASIBLE else "?"
gs=[33,35,36,37,38,39,40,41,43,44,46,47,48,49,51,52,54,55,57,59,60,62,63,65,68,71,76,79]
for g in gs:
    st=[]
    for m in range((2*g-bound(g))//2, g//2+1, -1):   # 2g>=F+t with F=2m-1, t>=bound+1; |S|=2(m-1)-g>=1
        if not 1<=2*(m-1)-g<=m-2: continue
        r=solve(g,m,15)
        if isinstance(r,list):
            L={0,m}|{m+i for i in r}; v=invariants(L,2*m)
            assert v["g"]==g and v["leaf"] and v["t"]>bound(g)
            print(g,"FOUND m",m,"S",r,"t",v["t"],"bound",bound(g),flush=True); break
        st.append((m,r))
    else: print(g,"not found",st,flush=True)
