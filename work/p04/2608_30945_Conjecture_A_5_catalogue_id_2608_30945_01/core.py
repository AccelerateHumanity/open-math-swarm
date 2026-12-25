# Core digraph on n non-terminals (arbitrary arcs, terminal adjacency) + leaves (no in-arcs) of type (J subset T, S subset core) with variable multiplicity.
# CP-SAT over multiplicities/capacities: condition holds, and no contraction (core or leaf) preserves it.
import sys, random, time
from ortools.sat.python import cp_model
pc=[bin(i).count('1') for i in range(1<<16)]
def kappa(n,out,adjT,Tp,dead):
    """list over S of max number of disjoint paths S->Tp in core minus dead (starts included)"""
    alive=((1<<n)-1)&~dead; best=[99]*(1<<n)
    pre=sum(1<<v for v in range(n) if adjT[v]&Tp)&alive
    cut={}
    X=alive
    while True:
        al=alive&~X; R=pre&al
        while True:
            R2=R
            for v in range(n):
                if al>>v&1 and out[v]&R: R2|=1<<v
            if R2==R: break
            R=R2
        fr=((1<<n)-1)&~R   # S subset of fr is separated by X
        cut[fr]=min(cut.get(fr,99),pc[X])
        if X==0: break
        X=(X-1)&alive
    for fr,x in cut.items(): best[fr]=min(best[fr],x)
    for v in range(n):
        for S in range(1<<n):
            if not S>>v&1: best[S]=min(best[S],best[S|1<<v])
    return best
def kap_from(n,out,adjT,Tp,dead,v): # disjoint paths from core vertex v
    return kappa(n,out,adjT,Tp,dead|1<<v)[out[v]&~dead&~(1<<v)]
def solve(k,n,out,adjT,M=12,tl=20,preleaves=True):
    F=(1<<k)-1; KS={}; 
    for d in [None]+list(range(n)):
        for Tp in range(1,F+1): KS[d,Tp]=kappa(n,out,adjT,Tp,0 if d is None else 1<<d)
    base={}
    for d in [None]+[p for p in range(n) if adjT[p]]:
        for Tp in range(1,F+1):
            base[d,Tp]=sum(1 for v in range(n) if v!=d and (adjT[v]&Tp or kap_from(n,out,adjT,Tp,0 if d is None else 1<<d,v)>=pc[Tp]))
    if base[None,F]<n: return 'NA',None,None
    md=cp_model.CpModel(); keys=[key for key in base if not(key[0] is not None and key[1]==F)]
    types={}
    for J in range(0,F+1 if preleaves else 1):
        for S in range(1<<n):
            sig=tuple(1 if (J&Tp or KS[d,Tp][S]>=pc[Tp]) else 0 for d,Tp in keys)
            if not dict(zip(keys,sig))[None,F]: continue
            types.setdefault((J,sig),S)
    m={(J,S):(md.NewIntVar(0,M,''),dict(zip(keys,sig))) for (J,sig),S in types.items()}
    c=[md.NewIntVar(1,k*M,'') for _ in range(k)]
    md.Add(sum(c)==n+sum(x for x,_ in m.values())); 
    C=lambda Tp: sum(c[t] for t in range(k) if Tp>>t&1)
    f={key:base[key]+sum(x for x,s in m.values() if s[key]) for key in keys}
    for Tp in range(1,F+1): md.Add(f[None,Tp]>=C(Tp))
    tight={}
    for Tp in range(1,F):
        tight[Tp]=md.NewBoolVar(''); md.Add(f[None,Tp]<=C(Tp)).OnlyEnforceIf(tight[Tp])
    for p in range(n):
        if not adjT[p]: continue
        z={}
        for Tp in range(1,F):
            if adjT[p]&~Tp: z[Tp]=md.NewBoolVar(''); md.Add(f[p,Tp]<=C(Tp)-1).OnlyEnforceIf(z[Tp])
        for a in range(k):
            if adjT[p]>>a&1: md.AddBoolOr([z[Tp] for Tp in z if not Tp>>a&1])
    for (J,S),(x,s) in m.items():
        if not J: continue
        u=md.NewBoolVar(''); md.Add(x==0).OnlyEnforceIf(u.Not())
        for a in range(k):
            if J>>a&1: md.AddBoolOr([u.Not()]+[tight[Tp] for Tp in tight if not Tp>>a&1 and s[None,Tp]])
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=tl
    r=s.Solve(md)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE): return 'SAT',{key:s.Value(x) for key,(x,_) in m.items() if s.Value(x)},[s.Value(x) for x in c]
    return ('UNSAT' if r==cp_model.INFEASIBLE else 'UNK'),None,None
if __name__=='__main__':
    k,n=int(sys.argv[1]),int(sys.argv[2]); lim=float(sys.argv[3]); rng=random.Random(int(sys.argv[4])); pl=int(sys.argv[5]); t0=time.time(); cnt={}
    while time.time()-t0<lim:
        d=rng.random()*0.7; e=rng.random()*0.5+0.05
        out=[sum(1<<w for w in range(n) if w!=v and rng.random()<d) for v in range(n)]
        adj=[sum(1<<t for t in range(k) if rng.random()<e) for v in range(n)]
        if sum(1 for a in adj if a)<k-(1 if pl else 0): continue
        r,m,c=solve(k,n,out,adj,preleaves=bool(pl)); cnt[r]=cnt.get(r,0)+1
        if r=='SAT': print('SAT out',out,'adj',adj,'leaves',m,'c',c,flush=True)
        if cnt.get('SAT',0)>=3: break
    print(k,n,pl,cnt)
