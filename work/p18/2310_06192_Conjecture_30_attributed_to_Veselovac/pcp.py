# Piece-level search. Some blocks T_a are used as whole pieces (clearable at root distance in OK[(a,l)], l = chain above), others expanded.
import sys,time
from ortools.sat.python import cp_model
from cp import tree,dist
OK={(3,0):set(range(1,8)),(3,1):set(range(2,9)),(3,2):set(range(3,11)),(4,0):set(range(1,9))}
def solve(m,l=0,d=None,r=None,expand=1,a=3,tl=60,workers=2,lmax=2,verbose=False):
    par,dep=tree(m,l);n=len(par)
    blocks=[v for v in range(2**(m-a)-1,2**(m-a+1)-1)]
    exp=set(blocks[:expand]) if isinstance(expand,int) else set(expand)
    if r is not None:
        x=r
        while dep[x]>m-a: x=par[x]
        if dep[x]==m-a: exp.add(x)
    def under(v):
        while dep[v]>m-a: v=par[v]
        return v
    free=[v for v in range(n) if dep[v]<m-a or under(v) in exp]
    D={v:[dist(par,dep,v,u) for u in range(n)] for v in free+blocks}
    M=cp_model.CpModel();inn={v:[] for v in free};cover={v:[] for v in free};w={};rec=[]
    for v in free:
        if v==r: continue
        t=[(M.NewBoolVar(''),u,D[v][u]) for u in free if u!=v]
        if d is not None: t.append((M.NewBoolVar(''),-1,d+dep[v]))
        for b,u,k in t:
            cover[v].append(b); rec.append((b,('v',v,u)))
            if u>=0: inn[u].append((b,k))
        w[v]=t
    for B in blocks:
        if B in exp: continue
        opts=[];ch=[];x=B
        for c in range(0,lmax+1):
            if (a,c) not in OK: break
            if c: x=par[x]; ch.append(x)
            if x<0 or x==r: break
            for u in free+([-1] if d is not None else []):
                if u in ch: continue
                dl=d+dep[B] if u<0 else D[B][u]
                if dl not in OK[(a,c)]: continue
                if u>=0 and dist(par,dep,u,x)+c!=dl: continue
                b=M.NewBoolVar('');opts.append(b);rec.append((b,('p',B,c,u)))
                if u>=0: inn[u].append((b,2**(a+1)-1+c))
                for y in ch: cover[y].append(b)
        M.AddExactlyOne(opts)
    for v in free:
        if v==r: continue
        M.AddExactlyOne(cover[v])
        # in-sum +1 = k if v jumps itself; 0 if swallowed by a piece's chain
        M.Add(sum(k*b for b,k in inn[v])==sum((k-1)*b for b,u,k in w[v]))
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=tl;S.parameters.num_workers=workers
    c=S.Solve(M)
    if c in(cp_model.OPTIMAL,cp_model.FEASIBLE): return [x for b,x in rec if S.Value(b)]
    return False if c==cp_model.INFEASIBLE else None
if __name__=="__main__":
    a=sys.argv;m=int(a[1]);ex=int(a[2]);
    for d in range(int(a[3]),int(a[4])):
        out=[]
        for l in range(0,d):
            t=time.time();x=solve(m,l,d,expand=ex,tl=30);out.append(('+' if x else '-' if x is False else '?')+str(round(time.time()-t)))
        print(m,d,out,flush=True)
