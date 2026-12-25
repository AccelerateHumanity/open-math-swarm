"""Family with growing bulk at the end: rows 0..n0-1 fixed head, rows n0..n-1 blocks of 4 (+2 odd cols,0,-2 odd cols,0)."""
import sys,time,random
from sq import dP,dQ,latin
from ortools.sat.python import cp_model
def mk(n0,z):
    if n0%4==0: return [('P',0,z[0]),('P',4,z[1]),('Q',8,z[2])],11
    return [('P',0,z[0]),('Q',4,z[1]),('Q',7,z[2]),],10
def blk(i,c):
    o=c%2
    return 2*o if i%4==0 else -2*o if i%4==2 else 0
def delta(cfg,n,r,c):
    n0,z=cfg; gs,H=mk(n0,z)
    if r<H:
        for k,r0,zz in reversed(gs):
            if r>=r0: return dP(r-r0,(c-zz)%n) if k=='P' else dQ(r-r0,c,zz)
    if n0%4==2 and r<H+8: return blk(r-H,c)
    if r>=n0: return blk(r-n0,c)
    return 0
def square(cfg,n): return [[(r+c+delta(cfg,n,r,c))%n for c in range(n)] for r in range(n)]
def specials(cfg):
    n0,z=cfg
    return [(2,z[0]+3),(6,z[1]+3),(9,z[2])] if n0%4==0 else [(2,z[0]+3),(5,z[1]),(8,z[2])]
def cmap(C1,C2,m,c): return c+2*m*(c>=C1)+2*m*(c>=C2)
def block(n0,C1,C2,var,m):
    out=[]; D2=C2+2*m; ab,ff=(C1,D2) if var==0 else (D2,C1)
    for i in range(m):
        t=2*(m-1-i)
        out+=[(n0+4*i,ab+1+t),(n0+4*i+1,ff+1+t),(n0+4*i+2,ab+t),(n0+4*i+3,ff+t)]
    return out
def extend(cfg,C1,C2,var,T,m): return [(r,cmap(C1,C2,m,c)) for r,c in T]+block(cfg[0],C1,C2,var,m)
def istrans(cfg,n,E): return all(sorted(x)==list(range(n)) for x in ([e[0] for e in E],[e[1] for e in E],[(r+c+delta(cfg,n,r,c))%n for r,c in E]))
def dom(cfg,miss,C1,C2):
    n=cfg[0]; sp=specials(cfg); P=[]
    for r in range(n):
        ds=[delta(cfg,n,r,c) for c in range(n)]; M=max(ds); w=M-1 if r==sp[miss][0] else M
        q=[]
        for c in range(n):
            if ds[c]!=w: continue
            s=(r+c+w)%n
            if (C1<=c<C2)==(C1<=s<C2): continue
            if all(delta(cfg,n+4*m,r,cmap(C1,C2,m,c))==w for m in(1,2,3)): q.append((c,s))
        if not q: return None
        P.append(q)
    return P
def solve(cfg,miss,C1,C2,avoid=(),tl=10):
    P=dom(cfg,miss,C1,C2)
    if P is None: return None
    n=cfg[0]; M=cp_model.CpModel(); cs=[[] for _ in range(n)]; ss=[[] for _ in range(n)]; X={}
    for r,q in enumerate(P):
        l=[]
        for c,s in q:
            if (r,c) in avoid: continue
            v=M.NewBoolVar(''); X[r,c]=v; l.append(v); cs[c].append(v); ss[s].append(v)
        M.AddExactlyOne(l)
    if any(not x for x in cs+ss): return None
    for x in cs+ss: M.AddExactlyOne(x)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=1
    st=S.Solve(M)
    if st in(cp_model.OPTIMAL,cp_model.FEASIBLE): return [k for k in X if S.Value(X[k])]
    return False if st==cp_model.INFEASIBLE else 'TO'
