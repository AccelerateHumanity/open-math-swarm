# base = square of order N=n0+4*m0, inserted 4m rows after row H=h+4t, 2m columns before p1 and before p2=p1+N/2
import sys,json
from ortools.sat.python import cp_model
from fam import *
MS=[0,1,2,3,9,10]
def bulk(n0,m0,t,m,p1,arr):
    H=n0+4*t;N=n0+4*m0;p2=p1+N//2
    st=[p1,p2+2*m];s02=st[arr];s13=st[1-arr];e0=s02%2;out=[]
    for j in range(m):
        for i,s,e in((0,s02,e0),(2,s02,1-e0),(1,s13,0),(3,s13,1)): out.append((H+4*j+i,s+2*m-1-2*j-e))
    return out
def lift(H,m,p1,p2,r,c): return (r+(4*m if r>=H else 0), c+(2*m if c>=p1 else 0)+(2*m if c>=p2 else 0))
def cells(n0,m0,t,p1,arr):
    N=n0+4*m0;H=n0+4*t;p2=p1+N//2
    al={};forb=[]
    for m in MS:
        n=N+4*m;S=set()
        for r,c in bulk(n0,m0,t,m,p1,arr):
            d=delta(n0,m0+m,r,c)
            if d!=(2 if (r-H)%4==0 else 0): return None
            S.add((r+c+d)%n)
        assert len(S)==4*m; forb.append(S)
    for r in range(N):
        for c in range(N):
            ok=True;d0=None
            for m,S in zip(MS,forb):
                R,C=lift(H,m,p1,p2,r,c);d=delta(n0,m0+m,R,C)
                if d0 is None: d0=d
                if d!=d0 or (R+C+d)%(N+4*m) in S: ok=False;break
            if ok: al[r,c]=(d0,(r+c+d0)%N)
    return al
def rowmax(n0,m0): return [max(delta(n0,m0,a,b) for b in range(n0+4*m0)) for a in range(n0+4*m0)]
def solve(n0,m0,t,p1,arr,miss,T=20,avoid=(),seed=0):
    al=cells(n0,m0,t,p1,arr)
    if al is None: return 'none'
    N=n0+4*m0;mx=rowmax(n0,m0);sp=specials(n0);mr=sp[miss][0]
    m=cp_model.CpModel();x={}
    for (r,c),(d,s) in al.items():
        if (r,c)==sp[miss] or (r,c) in avoid: continue
        if d>=mx[r]-(r==mr): x[r,c,s]=m.NewBoolVar('')
    for k in range(3):
        for i in range(N): m.AddExactlyOne(v for q,v in x.items() if q[k]==i)
    s=cp_model.CpSolver();s.parameters.max_time_in_seconds=T;s.parameters.num_workers=4;s.parameters.random_seed=seed
    r=s.Solve(m)
    if r in(2,4): return sorted((q[0],q[1]) for q,v in x.items() if s.Value(v))
    return s.StatusName(r)
if __name__=='__main__':
    m0=int(sys.argv[1])
    for n0 in(28,30):
        for t in range(m0+1):
            o=[]
            for p1 in range(0,(n0+4*m0)//2+1):
                for a in(0,1):
                    r=solve(n0,m0,t,p1,a,2,10)
                    if isinstance(r,list) or r=='UNKNOWN': o.append((p1,a,r=='UNKNOWN'))
            print(n0,m0,t,o,flush=True)
