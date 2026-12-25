# is K_{2,4}[K_2] 4-choosable?  adversary local search: hubs a1a2|b1b2 (clique pairs), leaves blown up
import random,itertools,sys,time
def bad(S,L1,L2):
    x=L1-S;y=L2-S
    return (not x) or (not y) or (len(x)==1 and x==y)
def cover(A1,A2,B1,B2,m,rng,C):
    Ss=list({frozenset((a,b,c,d)) for a in A1 for b in A2 if a!=b for c in B1 for d in B2 if c!=d})
    cand=[]
    U=range(C)
    for L in itertools.combinations(U,4):
        L=frozenset(L); s=frozenset(i for i,S in enumerate(Ss) if len(L-S)<=1)
        if s: cand.append(s)
    for five in itertools.combinations(U,5):
        for x,y in itertools.combinations(five,2):
            F=frozenset(five);L1=F-{x};L2=F-{y}
            s=frozenset(i for i,S in enumerate(Ss) if bad(S,L1,L2))
            if s: cand.append(s)
    return Ss,cand
from ortools.sat.python import cp_model
def mincover(n,cand,m):
    cs=sorted(set(cand),key=len,reverse=True)
    if len(cs[0])*m<n: return False
    M=cp_model.CpModel();v=[M.NewBoolVar('')for _ in cs]
    by=[[] for _ in range(n)]
    for i,c in enumerate(cs):
        for e in c: by[e].append(v[i])
    for b in by:
        if not b: return False
        M.AddBoolOr(b)
    M.Add(sum(v)<=m); s=cp_model.CpSolver();s.parameters.num_workers=1;s.parameters.max_time_in_seconds=20
    r=s.Solve(M); return r in(cp_model.OPTIMAL,cp_model.FEASIBLE) or (None if r==cp_model.UNKNOWN else False)
if __name__=="__main__":
    rng=random.Random(1); m=int(sys.argv[1]);t0=time.time();seen=set();N=0;unk=0
    while time.time()-t0<float(sys.argv[2]):
        C=rng.choice([5,6,7,8,9]); Ls=[frozenset(rng.sample(range(C),4)) for _ in range(4)]
        if rng.random()<.5: Ls[1]=Ls[0]
        key=(C,tuple(tuple(sorted(l)) for l in Ls))
        if key in seen: continue
        seen.add(key); Ss,cand=cover(*Ls,m,rng,C)
        r=mincover(len(Ss),cand,m);N+=1
        if r is None: unk+=1
        if r: print("NOT 4-choosable",m,[sorted(l) for l in Ls],"same-hub-lists:",Ls[0]==Ls[1] and Ls[2]==Ls[3],len(Ss),flush=True); 
    print("done",N,"unk",unk)
