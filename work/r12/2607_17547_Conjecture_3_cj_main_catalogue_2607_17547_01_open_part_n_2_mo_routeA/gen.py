"""general layout: string over P,Q,B(block of 4),F(free row); z for each P/Q; growing bulk at rows>=n0"""
import sys,time,random,itertools
from sq import dP,dQ,latin
from ortools.sat.python import cp_model
SZ={'P':4,'Q':3,'B':4,'F':1}
def blk(i,c):
    o=c%2
    return 2*o if i%4==0 else -2*o if i%4==2 else 0
class Cfg:
    def __init__(s,lay,n0,z):
        s.n0=n0; s.lay=lay; s.z=z; s.row=[]; s.sp=[]; k=0; r=0
        for ch in lay:
            if ch in'PQ':
                s.sp.append((r+2,z[k]+3) if ch=='P' else (r+1,z[k]))
            for i in range(SZ[ch]): s.row.append((ch,i,z[k] if ch in'PQ' else 0))
            if ch in'PQ':k+=1
            r+=SZ[ch]
        while len(s.row)<n0: s.row.append(('F',0,0))
        assert len(s.row)==n0
    def d(s,n,r,c):
        if r>=s.n0: return blk(r-s.n0,c)
        ch,i,z=s.row[r]
        return dP(i,(c-z)%n) if ch=='P' else dQ(i,c,z) if ch=='Q' else blk(i,c) if ch=='B' else 0
    def sq(s,n): return [[(r+c+s.d(n,r,c))%n for c in range(n)] for r in range(n)]
def cmap(C1,C2,m,c): return c+2*m*(c>=C1)+2*m*(c>=C2)
def rowdom(cfg,r,C1,C2,loss):
    n=cfg.n0; ds=[cfg.d(n,r,c) for c in range(n)]; w=max(ds)-loss; q=[]
    for c in range(n):
        if ds[c]!=w: continue
        s=(r+c+w)%n
        if (C1<=c<C2)!=(C1<=s<C2) and all(cfg.d(n+4*m,r,cmap(C1,C2,m,c))==w for m in(1,2,3)): q.append((c,s))
    return q
def solve(cfg,miss,C1,C2,avoid=(),tl=5,force=None):
    n=cfg.n0; M=cp_model.CpModel(); cs=[[] for _ in range(n)]; ss=[[] for _ in range(n)]; X={}
    for r in range(n):
        l=[]
        for c,s in rowdom(cfg,r,C1,C2,1 if r==cfg.sp[miss][0] else 0):
            if (r,c) in avoid: continue
            v=M.NewBoolVar(''); X[r,c]=v; l.append(v); cs[c].append(v); ss[s].append(v)
        if not l: return None
        M.AddExactlyOne(l)
    if any(not x for x in cs+ss): return None
    for x in cs+ss: M.AddExactlyOne(x)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=1
    st=S.Solve(M)
    if st in(cp_model.OPTIMAL,cp_model.FEASIBLE): return [k for k in X if S.Value(X[k])]
    return False if st==cp_model.INFEASIBLE else 'TO'
def block(n0,C1,C2,var,m):
    out=[]; D2=C2+2*m; ab,ff=(C1,D2) if var==0 else (D2,C1)
    for i in range(m):
        t=2*(m-1-i)
        out+=[(n0+4*i,(ab|1)+t),(n0+4*i+1,ff+1+t),(n0+4*i+2,ab+ab%2+t),(n0+4*i+3,ff+t)]
    return out
def extend(cfg,C1,C2,var,T,m): return [(r,cmap(C1,C2,m,c)) for r,c in T]+block(cfg.n0,C1,C2,var,m)
def istrans(cfg,n,E): return all(sorted(x)==list(range(n)) for x in ([e[0] for e in E],[e[1] for e in E],[(r+c+cfg.d(n,r,c))%n for r,c in E]))
def scan(lay,n0,lim=60,maxc=200,verbose=True):
    gk=[ch for ch in lay if ch in'PQ']; t0=time.time(); full=[]; bestall=0
    for C1 in range(n0//2+1):
        C2=C1+n0//2
        Z=[]
        for g in range(3):
            ok=[]
            for z in range(gk[g]=='Q',n0,2):
                zz=[int(k=='Q') for k in gk]; zz[g]=z; cfg=Cfg(lay,n0,zz); r0=cfg.sp[g][0]-(2 if gk[g]=='P' else 1)
                if all(rowdom(cfg,r,C1,C2,0) for r in range(r0,r0+SZ[gk[g]])) and rowdom(cfg,cfg.sp[g][0],C1,C2,1) and latin(cfg.sq(n0)) and latin(cfg.sq(n0+4)): ok.append(z)
            Z.append(ok)
        co=list(itertools.product(*Z)); random.shuffle(co)
        for z in co[:maxc]:
            if time.time()-t0>lim: return full,bestall
            cfg=Cfg(lay,n0,z); r=0
            for i in range(3):
                T=solve(cfg,i,C1,C2)
                r+=isinstance(T,list)
            bestall=max(bestall,r)
            if r==3: full.append((z,C1,C2))
    return full,bestall
if __name__=="__main__":
    t0=time.time()
    n0=int(sys.argv[1]); lim=float(sys.argv[2])
    L={28:'PPQ',30:'PQQBB',32:'PPQB',34:'PQQBBB',36:'PPQBB'}[n0]
    free=n0-sum(SZ[c] for c in L)
    P=sorted(set(itertools.permutations(L)))
    lays=[''.join(p) for p in P]
    random.seed(3)
    ext=[]
    for _ in range(3000):
        x=list(L)+['F']*random.randrange(0,free+1); random.shuffle(x); ext.append(''.join(x))
    for l in lays+ext:
        if time.time()-t0>lim: break
        f,b=scan(l,n0,30)
        if b>=2: print(l,n0,len(f),b,f[:12],round(time.time()-t0),flush=True)
def joint(cfg,C1,C2,tl=30,extra=()):
    n=cfg.n0; M=cp_model.CpModel(); V=[]
    for lr in [x[0] for x in cfg.sp]+list(extra):
        cs=[[] for _ in range(n)]; ss=[[] for _ in range(n)]; X={}
        for r in range(n):
            l=[]
            for c,s in rowdom(cfg,r,C1,C2,1 if r==lr else 0):
                v=M.NewBoolVar(''); X[r,c]=v; l.append(v); cs[c].append(v); ss[s].append(v)
            if not l: return None
            M.AddExactlyOne(l)
        if any(not x for x in cs+ss): return None
        for x in cs+ss: M.AddExactlyOne(x)
        V.append(X)
    for k in V[0]:
        if all(k in X for X in V): M.Add(sum(X[k] for X in V)<=len(V)-1)
    S=cp_model.CpSolver(); S.parameters.max_time_in_seconds=tl; S.parameters.num_workers=1
    st=S.Solve(M)
    if st in(cp_model.OPTIMAL,cp_model.FEASIBLE): return [[k for k in X if S.Value(X[k])] for X in V]
    return st
