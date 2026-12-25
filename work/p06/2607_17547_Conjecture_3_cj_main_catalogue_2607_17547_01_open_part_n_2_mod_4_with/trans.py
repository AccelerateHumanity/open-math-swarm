import sys,random
from ortools.sat.python import cp_model
from fam import *
def bulk(n0,m,p1,p2,arr):
    h=len(HEAD[n0]);out=[]
    st=[p1,p2+2*m]
    s02=st[arr];s13=st[1-arr]
    for j in range(m):
        e0=0 if s02%2==0 else 1
        for i,s,e in((0,s02,e0),(2,s02,1-e0),(1,s13,0),(3,s13,1)):
            out.append((h+4*j+i,s+2*m-1-2*j-e))
    return out
def lift(n0,m,p1,p2,r0,c0):
    h=len(HEAD[n0])
    return (r0 if r0<h else r0+4*m, c0+(2*m if c0>=p1 else 0)+(2*m if c0>=p2 else 0))
def symmap(n0,m,p1,p2,arr):
    n=n0+4*m;S=set()
    for r,c in bulk(n0,m,p1,p2,arr):
        s=(r+c+delta(n0,m,r,c))%n
        if s in S or delta(n0,m,r,c)!=(2 if (r-len(HEAD[n0]))%4==0 else 0): return None
        S.add(s)
    return {s:i for i,s in enumerate(x for x in range(n) if x not in S)}
def cells(n0,p1,p2,arr):
    ms=[0,1,2,7,8];maps=[symmap(n0,m,p1,p2,arr) for m in ms]
    if None in maps: return None
    al={}
    for r in range(n0):
        for c in range(n0):
            v=set()
            for m,mp in zip(ms,maps):
                R,Co=lift(n0,m,p1,p2,r,c);d=delta(n0,m,R,Co)
                v.add((d,mp.get((R+Co+d)%(n0+4*m))))
            if len(v)==1:
                d,s=v.pop()
                if s is not None: al[r,c]=(d,s)
    return al
def solve(n0,p1,p2,arr,miss,T=20,avoid=(),seed=0):
    al=cells(n0,p1,p2,arr)
    if al is None: return None
    h=len(HEAD[n0]);mx=[max(delta(n0,2,a,b) for b in range(n0+8)) for a in range(h)]+[0]*(n0-h)
    sp=specials(n0);mr=sp[miss][0]
    m=cp_model.CpModel();x={}
    for (r,c),(d,s) in al.items():
        if r==mr and (r,c)==sp[miss]: continue
        if d>=mx[r]-(1 if r==mr else 0) and (r,c) not in avoid: x[r,c,s]=m.NewBoolVar('')
    for k in range(3):
        for i in range(n0): m.AddExactlyOne(v for t,v in x.items() if t[k]==i)
    s=cp_model.CpSolver();s.parameters.max_time_in_seconds=T;s.parameters.num_workers=4;s.parameters.random_seed=seed
    r=s.Solve(m)
    if r in(2,4): return sorted((t[0],t[1]) for t,v in x.items() if s.Value(v))
    return s.StatusName(r)
if __name__=='__main__':
    n0=int(sys.argv[1]);random.seed(1)
    for miss in range(3):
        cand=[(p1,p2,a) for p1 in range(0,n0+1) for p2 in range(p1,n0+1) for a in(0,1)]
        random.shuffle(cand);cnt=0;tot=0
        for p1,p2,a in cand:
            t=solve(n0,p1,p2,a,miss,5)
            tot+=1
            if isinstance(t,list): print(miss,(p1,p2,a),t,flush=True);cnt+=1
            if cnt>=6 or tot>400: break
        print('miss',miss,'found',cnt,'of',tot,flush=True)
