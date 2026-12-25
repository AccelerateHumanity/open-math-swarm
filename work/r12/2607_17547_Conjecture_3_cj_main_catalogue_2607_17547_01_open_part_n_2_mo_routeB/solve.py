import sys,json,time
from ortools.sat.python import cp_model
from sq import *
def solve(h,miss,avoid,bulk=None,tl=60):
    """transversal omitting special #miss, containing the others, avoiding set avoid.
    bulk=(A,B,C,E,u,v): rows A..h-B-1 have col r+u, rows h+C..2h-E-1 col r+v"""
    n=2*h; m=cp_model.CpModel(); x={}
    sp=specials(h)
    fixed={}
    if bulk:
        A,B,C,E,u,v=bulk
        for r in range(A,h-B): fixed[r]=(r+u)%n
        for r in range(h+C,n-E): fixed[r]=(r+v)%n
    if len(set(fixed.values()))<len(fixed): return None
    syms={(r+c+delta(h,r,c))%n for r,c in fixed.items()}
    if len(syms)<len(fixed): return None
    cols=set(fixed.values())
    R={};C_={};S={}
    for r in range(n):
        if r in fixed: continue
        for c in range(n):
            if c in cols or (r,c) in avoid: continue
            d=delta(h,r,c); s=(r+c+d)%n
            if s in syms: continue
            y=m.NewBoolVar(''); x[r,c]=(y,d)
            R.setdefault(r,[]).append(y);C_.setdefault(c,[]).append(y);S.setdefault(s,[]).append(y)
    k=n-len(fixed)
    if len(R)<k or len(C_)<k or len(S)<k: return None
    for G in(R,C_,S):
        for l in G.values(): m.AddExactlyOne(l)
    m.Add(sum(y*d for y,d in x.values())==h)
    for i,e in enumerate(sp):
        if i!=miss:
            if e not in x: return None
            m.Add(x[e][0]==1)
        elif e in x: m.Add(x[e][0]==0)
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=2
    st=s.Solve(m)
    if st in(cp_model.OPTIMAL,cp_model.FEASIBLE):
        T=dict(fixed)
        for (r,c),(y,d) in x.items():
            if s.Value(y): T[r]=c
        return [T[r] for r in range(n)]
    return 'inf' if st==cp_model.INFEASIBLE else 'to'
def istrans(h,T):
    n=2*h
    return sorted(T)==list(range(n)) and len({(r+T[r]+delta(h,r,T[r]))%n for r in range(n)})==n
