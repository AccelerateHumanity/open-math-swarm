# Two-layer family: Q = pre-terminals with terminal sets H[q]; leaves of out-neighbourhood S subset Q, |S|>=k, multiplicity m_S (variable).
# For each H, CP-SAT looks for multiplicities m and capacities c such that the condition holds and no contraction preserves it.
import sys, itertools, random, time
from ortools.sat.python import cp_model
def solve(k,H,M=30,tl=20):
    n=len(H); md=cp_model.CpModel()
    Ss=[S for S in range(1,1<<n) if bin(S).count('1')>=k]
    m={S:md.NewIntVar(0,M,'m%d'%S) for S in Ss}
    c=[md.NewIntVar(1,3*M,'c%d'%t) for t in range(k)]
    tot=sum(m.values())+n; md.Add(sum(c)==tot); md.Add(sum(m.values())<=2*M)
    N=[sum(1<<q for q in range(n) if H[q]&Tp) for Tp in range(1<<k)]
    def f(Tp,p=None):
        nb=N[Tp]
        if p is not None: nb&=~(1<<p)
        j=bin(Tp).count('1')
        return bin(nb).count('1')+sum(m[S] for S in Ss if bin(S&nb).count('1')>=j)
    C=lambda Tp: sum(c[t] for t in range(k) if Tp>>t&1)
    for Tp in range(1,1<<k): md.Add(f(Tp)>=C(Tp))
    for p in range(n):
        # bad[p,T']: contraction of p breaks T'
        z={}
        for Tp in range(1,(1<<k)-1):
            if not (H[p]&~Tp): continue
            z[Tp]=md.NewBoolVar('z'); md.Add(f(Tp,p)<=C(Tp)-1).OnlyEnforceIf(z[Tp])
        for a in range(k):
            if H[p]>>a&1: md.AddBoolOr([z[Tp] for Tp in z if not Tp>>a&1])
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=tl
    r=s.Solve(md)
    if r in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return 'SAT',{S:s.Value(m[S]) for S in Ss if s.Value(m[S])},[s.Value(x) for x in c]
    return ('UNSAT' if r==cp_model.INFEASIBLE else 'UNK'),None,None
def canon(k,H):
    best=None
    for pi in itertools.permutations(range(k)):
        g=tuple(sorted(sum(1<<pi[t] for t in range(k) if h>>t&1) for h in H))
        if best is None or g<best: best=g
    return best
if __name__=='__main__':
    k,n=int(sys.argv[1]),int(sys.argv[2]); lim=float(sys.argv[3]); t0=time.time()
    seen=[H for H in itertools.combinations_with_replacement(range(1,1<<k),n) if canon(k,H)==H]
    random.Random(1).shuffle(seen); print(k,n,'classes',len(seen),flush=True); cnt={}
    for H in seen:
        if time.time()-t0>lim: print('time'); break
        r,m,c=solve(k,H); cnt[r]=cnt.get(r,0)+1
        if r=='SAT': print('SAT',H,m,c,flush=True); 
        if cnt.get('SAT',0)>=5: break
    print(cnt)
