import fam,itertools,sys,random,time
import trans2
from trans2 import *
trans2.MS[:]=[0,1,20]
A1=([[0,1,3,0,0],[0,1,1,2,0],[1,-2,-2,-1,0],[-1,0,-2,-1,0]],[(0,2),(0,2),(0,-2),(0,-2)])
A2=fam.A
A3=([[0,3,0,0,1,3,0,0,3,0],[0,1,1,1,2,0,1,2,0,2],[0,-2,-1,1,-2,-2,-1,0,-2,-1],[0,-2,0,-2,-1,-1,0,-2,-1,-1]],[(0,2),(0,2),(0,-2),(0,-2)])
B2=([[0,3,0,0,1],[2,0,1,1],[0,-2,-1,-1],[-2,-1,0,0,-3,0]],[(0,2),(2,0),(0,-2),(-2,0)])
fam.BL.clear();fam.BL.update(A=A1,D=A2,E=A3,B=fam.B,F=B2,C=fam.C)
fam.SPEC.clear();fam.SPEC.update(A=(2,0),D=(0,4),E=(2,3),B=(0,4),F=(0,1),C=(1,0))
def uniq(n0):
    o=[]
    for a in range(len(HEAD[n0])):
        rs=[]
        for m in(0,1):
            row=[delta(n0,m,a,b) for b in range(n0+4*m)];M=max(row);rs.append([b for b in range(n0+4*m) if row[b]==M])
        if len(rs[0])==1: o.append((a,rs[0][0]))
    return o
def model(n0,cfgs,T,obj=True):
    """cfgs: list of (p,arr,(r,c) missed)"""
    N=n0;mx=rowmax(n0,0);m=cp_model.CpModel();X=[]
    for p,a,u in cfgs:
        al=cells(n0,0,0,p,a)
        if al is None: return None
        x={(r,c,s):m.NewBoolVar('') for (r,c),(d,s) in al.items() if (r,c)!=u and d>=mx[r]-(r==u[0])}
        for k in range(3):
            for i in range(N): m.AddExactlyOne(v for q,v in x.items() if q[k]==i)
        X.append(x)
    if len(X)>1:
        for q in X[0]:
            if all(q in x for x in X): m.AddBoolOr([x[q].Not() for x in X])
    s=cp_model.CpSolver();s.parameters.max_time_in_seconds=T;s.parameters.num_workers=1
    r=s.Solve(m)
    if r in(2,4): return [sorted((q[0],q[1]) for q,v in x.items() if s.Value(v)) for x in X]
if __name__=='__main__':
    n0=int(sys.argv[1]);L=n0//2;random.seed(int(sys.argv[2]))
    t0=time.time();cnt=0
    while time.time()-t0<float(sys.argv[3]):
        names=[random.choice('ADE'),random.choice('ADE'),'C'] if n0==28 else [random.choice('BF'),random.choice('BF'),random.choice('ADE')]
        random.shuffle(names);ws=[random.randrange(0,L) for _ in range(3)]
        fam.CFG[n0]=list(zip(names,ws));fam.HEAD[n0]=fam.head(n0)
        if not all(check(n0,m) for m in(0,1)): continue
        U=uniq(n0)
        if len({b for a,b in U})<len(U) or len({a+b+delta(n0,0,a,b) for a,b in U})<len(U): continue
        D={(a,b):L-a-delta(n0,0,a,b) for a,b in U}
        ps={u:[p for p in range(L,0,-1) if all((b-p)%L>=D[a,b] for a,b in U if (a,b)!=u)] for u in U}
        if not all(ps.values()): continue
        cnt+=1;ok=[]
        for u in U:
            ok.append([p for p in ps[u] if model(n0,[(p,0,u)],4)])
            if not ok[-1]: break
        if all(ok):
            got=None
            for q in itertools.islice(itertools.product(*ok),12):
                got=model(n0,[(p,i%2,u) for i,(p,u) in enumerate(zip(q,U))],15)
                if got: break
            print('GOOD' if got else 'single',names,ws,U,ok,(q,got) if got else '',flush=True)
    print('tested',cnt)
