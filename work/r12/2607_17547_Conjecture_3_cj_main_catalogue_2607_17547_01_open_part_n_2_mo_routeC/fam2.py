"""Family S(h,x): cyclic table of order 2h, gadgets in rows 0.., swapped rows (x, x+h-g) on odd columns."""
import sys,time,json
from ortools.sat.python import cp_model
from sq import dX,dK,SH
CFG={0:([('X',0,0),('X',4,SH),('K',8,13)],11,14),1:([('X',0,0),('K',4,7),('K',7,11)],10,11)}
def delta(h,x,r,c):
    G,L,g=CFG[h%2]; n=2*h; D=h-g; r%=n
    if r<L:
        for k,a,z in reversed(G):
            if r>=a: return dX(r-a,(c-z)%n) if k=='X' else dK(r-a,c,z)
    if c%2:
        if r==x%n: return D
        if r==(x+D)%n: return -D
    return 0
def specials(h): return [(a+2,3+z) if k=='X' else (a+1,z) for k,a,z in CFG[h%2][0]]
def latin(h,x):
    n=2*h; L=[[(r+c+delta(h,x,r,c))%n for c in range(n)] for r in range(n)]
    return all(len(set(y))==n for y in L) and all(len(set(y))==n for y in zip(*L))
def istrans(h,x,T):
    n=2*h; return sorted(T)==list(range(n)) and len({(r+T[r]+delta(h,x,r,T[r]))%n for r in range(n)})==n
def bounds(h,x,pad):
    L=CFG[h%2][1]; lo=min(0,x)-pad[0]; hi=max(L-1,x)+1+pad[1]
    return lo,hi,h+lo,h+hi           # arc1 rows hi..h+lo-1 col r+u ; arc2 rows h+hi..2h+lo-1 col r+u+1
def solve(h,x,miss,u,pad,avoid=(),tl=10,wk=1):
    n=2*h; lo,hi,lo2,hi2=bounds(h,x,pad)
    F={r%n:(r+u)%n for r in range(hi,lo2)}; F.update({r%n:(r+u+1)%n for r in range(hi2,n+lo)})
    if any(delta(h,x,r,c) for r,c in F.items()): return None
    cols=set(F.values()); syms={(r+c)%n for r,c in F.items()}
    if len(cols)<len(F) or len(syms)<len(F): return None
    sp=specials(h); X={}
    for r in range(n):
        if r in F: continue
        for c in range(n):
            if c in cols or (r,c) in avoid or (r,c)==sp[miss]: continue
            s=(r+c+delta(h,x,r,c))%n
            if s not in syms: X[r,c]=s
    if any(sp[i] not in X for i in range(3) if i!=miss): return 'nosp'
    T=dict(F)
    for i in range(3):
        if i!=miss:
            r,c=sp[i]
            if (r,c) not in X: return 'inf'
            s=X[r,c]; T[r]=c; X={k:t for k,t in X.items() if k[0]!=r and k[1]!=c and t!=s}
    while 1:
        G={}
        for (r,c),s in X.items():
            for k in(('r',r),('c',c),('s',s)): G.setdefault(k,[]).append((r,c))
        if len(G)<3*(n-len(T)): return 'inf'
        un=[v[0] for v in G.values() if len(v)==1]
        if not un: break
        r,c=un[0]; s=X[r,c]; T[r]=c; X={k:t for k,t in X.items() if k[0]!=r and k[1]!=c and t!=s}
    if len(T)<n:
        m=cp_model.CpModel(); V={k:m.NewBoolVar('') for k in X}
        for l in G.values(): m.AddExactlyOne([V[k] for k in l])
        s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=wk
        st=s.Solve(m)
        if st==cp_model.INFEASIBLE: return 'inf'
        if st not in(cp_model.OPTIMAL,cp_model.FEASIBLE): return 'to'
        T.update({k[0]:k[1] for k in V if s.Value(V[k])})
    T=[T[r] for r in range(n)]; assert istrans(h,x,T); return T
if __name__=="__main__":
    par=int(sys.argv[1]); h=80+par; pad=(3,3); t0=time.time()
    for x in sorted(range(-22,34),key=lambda x:abs(x-5)):
        if 0<=x<CFG[par][1]: continue
        assert latin(h,x)
        res=[]
        for u in range(-24,30):
            q=[]
            for miss in range(3):
                T=solve(h,x,miss,u,pad,tl=5)
                q.append('S' if isinstance(T,list) else {None:'N','inf':'-','to':'t','nosp':'.'}[T])
            if set(q)-set('-.N'): res.append((u,''.join(q)))
        print(h,x,res,round(time.time()-t0),flush=True)
