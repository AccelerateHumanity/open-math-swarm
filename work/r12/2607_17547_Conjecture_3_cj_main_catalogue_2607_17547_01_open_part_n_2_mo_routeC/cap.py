"""Uniform transversals: rows A..h-B-1 use column r+u, rows h+C..2h-E-1 use column r+u+1; the rest is a cap found by CP-SAT."""
import sys,json,time
from ortools.sat.python import cp_model
from sq import *
def solve(h,miss,avoid,A,B,C,E,u,tl=60):
    n=2*h; m=cp_model.CpModel(); x={}; sp=specials(h)
    F={r:(r+u)%n for r in range(A,h-B)}
    F.update({r:(r+u+1)%n for r in range(h+C,n-E)})
    if any(delta(h,r,c) for r,c in F.items()): return None
    cols=set(F.values()); syms={(r+c)%n for r,c in F.items()}
    if len(cols)<len(F) or len(syms)<len(F): return None
    G={}
    for r in range(n):
        if r in F: continue
        for c in range(n):
            if c in cols or (r,c) in avoid: continue
            d=delta(h,r,c); s=(r+c+d)%n
            if s in syms: continue
            y=m.NewBoolVar(''); x[r,c]=(y,d)
            for k in(('r',r),('c',c),('s',s)): G.setdefault(k,[]).append(y)
    if len(G)<3*(n-len(F)): return None
    for l in G.values(): m.AddExactlyOne(l)
    m.Add(sum(y*d for y,d in x.values())==h)
    for i,e in enumerate(sp):
        if e not in x: return None
        m.Add(x[e][0]==(i!=miss))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=1
    st=s.Solve(m)
    if st in(cp_model.OPTIMAL,cp_model.FEASIBLE):
        T=dict(F); T.update({k[0]:k[1] for k,v in x.items() if s.Value(v[0])})
        return [T[r] for r in range(n)]
    return 'inf' if st==cp_model.INFEASIBLE else 'to'
def istrans(h,T):
    n=2*h
    return sorted(T)==list(range(n)) and len({(r+T[r]+delta(h,r,T[r]))%n for r in range(n)})==n
if __name__=="__main__":
    a,B,dC,E=map(int,sys.argv[1:5]); t0=time.time(); got={}
    for tl in (4,30,120):
        for u in range(-8,22):
            for h in (51,50):
                for miss in range(3):
                    if got.get((h,miss),0)>=3: continue
                    A=params(h)['p']+1+a; C=A+dC; T=solve(h,miss,set(),A,B,C,E,u,tl)
                    if T is None or T=='inf': continue
                    if T=='to': print(h,miss,u,'to',flush=True); continue
                    assert istrans(h,T); got[h,miss]=got.get((h,miss),0)+1
                    print(h,miss,(A,B,C,E,u),T[:A],T[h-B:h+C],T[2*h-E:],round(time.time()-t0,1),flush=True)
