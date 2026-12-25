# Jump-tree model: every vertex v (not the target) jumps once to f(v); w(v)=1+sum of w over f^{-1}(v); need w(v)=dist(v,f(v)).
# w increases strictly along f, so f is automatically acyclic.
import sys,time
from ortools.sat.python import cp_model
def tree(m,l=0):
    b=2**(m+1)-1; par=[(i-1)//2 if i else (b if l else -1) for i in range(b)]+[b+i+1 if i+1<l else -1 for i in range(l)]
    dep=[(i+1).bit_length()-1 for i in range(b)]+[-1-i for i in range(l)]
    return par,dep
def dist(par,dep,x,y):
    s=0
    while x!=y:
        if dep[x]>dep[y]: x=par[x]
        else: y=par[y]
        s+=1
    return s
def solve(m,l=0,d=None,r=None,tl=60,workers=2):
    par,dep=tree(m,l);n=len(par);M=cp_model.CpModel()
    D=[[dist(par,dep,x,y) for y in range(n)] for x in range(n)]
    inn=[[] for _ in range(n)];wt=[0]*n
    for v in range(n):
        if v==r: continue
        t=[]
        for u in range(n):
            if u!=v: b=M.NewBoolVar(f"{v},{u}");t.append((b,D[v][u]));inn[u].append((b,D[v][u]))
        if d is not None: b=M.NewBoolVar(f"{v},o");t.append((b,d+dep[v]))
        M.AddExactlyOne([b for b,_ in t]);wt[v]=t
    for v in range(n):
        if v==r: continue
        M.Add(sum(k*b for b,k in inn[v])+1==sum(k*b for b,k in wt[v]))
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=tl;S.parameters.num_workers=workers
    c=S.Solve(M)
    if c in(cp_model.OPTIMAL,cp_model.FEASIBLE):
        f=[None]*n
        for u in range(n):
            for b,k in inn[u]:
                if S.Value(b): f[int(b.Name().split(',')[0])]=u
        for v in range(n):
            if v!=r and f[v] is None: f[v]=-1
        assert check(m,l,d,r,f)
        return f
    return False if c==cp_model.INFEASIBLE else None
def check(m,l,d,r,f):
    par,dep=tree(m,l);n=len(par);ch=[[] for _ in range(n)]
    for v in range(n):
        if v!=r and f[v]!=-1: ch[f[v]].append(v)
    seen=0
    st=[(r,0)] if r is not None else [(v,0) for v in range(n) if f[v]==-1]
    order=[v for v,_ in st]
    i=0
    while i<len(order): order+=ch[order[i]];i+=1
    if len(order)!=n or len(set(order))!=n: return False
    w=[1]*n
    for v in reversed(order):
        for c in ch[v]: w[v]+=w[c]
    return all(v==r or w[v]==(d+dep[v] if f[v]==-1 else dist(par,dep,v,f[v])) for v in range(n))
if __name__=="__main__":
    t=time.time()
    for v in (0,1,3,7,15): 
        x=solve(4,r=v);print("T4 r=",v,"FOUND" if x else x,round(time.time()-t,1),flush=True)
    for m,ds in((4,range(1,16)),(5,(1,5,10,15,18,20,21))):
        for d in ds:
            x=solve(m,0,d,tl=100);print("clear",m,"d",d,"FOUND" if x else x,round(time.time()-t,1),flush=True)
