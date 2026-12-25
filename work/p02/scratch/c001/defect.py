# defective Goldberg-Seymour: search d=3 (and 5) multigraphs on few vertices violating the bound
import random,time,itertools,sys
from ortools.sat.python import cp_model
random.seed(3)
def feas(n,mu,k,d):
    M=cp_model.CpModel();x={}
    E=[e for e in mu if mu[e]]
    for e in E:
        x[e]=[M.NewIntVar(0,min(d,mu[e]),'') for _ in range(k)];M.Add(sum(x[e])==mu[e])
    for v in range(n):
        for c in range(k):
            t=[x[e][c] for e in E if v in e]
            if t:M.Add(sum(t)<=d)
    s=cp_model.CpSolver();s.parameters.num_workers=1;s.parameters.max_time_in_seconds=20
    return s.Solve(M)
t0=time.time();cnt=0;unk=0
while time.time()-t0<240:
    d=random.choice([3,3,3,5]);k=random.randint(2,7);n=random.randint(3,9)
    D=k*d-1 if random.random()<.8 else k*d-random.randint(1,d)
    ds=[(D+0)]*n; mu={e:0 for e in itertools.combinations(range(n),2)};rem=ds[:]
    ew={e:random.choice([0,0,1,1,3,8]) for e in mu}
    dens=lambda S:sum(mu[e] for e in itertools.combinations(S,2))
    odd=[S for q in range(3,n+1,2) for S in itertools.combinations(range(n),q)]
    slack={S:k*(d*len(S)//2) for S in odd}
    # greedily add edges subject to degree & density constraints -> saturated instance
    es=[e for e in mu if ew[e]]
    while es:
        e=random.choices(es,[ew[f] for f in es])[0]
        if rem[e[0]]>0 and rem[e[1]]>0 and all(slack[S]>0 for S in odd if e[0] in S and e[1] in S):
            mu[e]+=1;rem[e[0]]-=1;rem[e[1]]-=1
            for S in odd:
                if e[0] in S and e[1] in S:slack[S]-=1
        else:
            es.remove(e)
    r=feas(n,mu,k,d);cnt+=1
    if r==cp_model.INFEASIBLE:print("COUNTER",d,k,n,{e:m for e,m in mu.items() if m},flush=True)
    elif r not in(cp_model.OPTIMAL,cp_model.FEASIBLE):unk+=1
print("tested",cnt,"unknown",unk)
