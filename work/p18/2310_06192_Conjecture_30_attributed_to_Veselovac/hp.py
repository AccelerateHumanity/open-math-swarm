# Hierarchical piece search. Pieces: (node y of height a, chain of c ancestors) with root distance in OK[(a,c)].
# inner: block roots (height 3) whose vertices are available as intermediate targets; elsewhere only pieces of height>=3 (and connectors).
import sys,time,random
from ortools.sat.python import cp_model
from cp import tree,dist
OK={}
def add(a,c,xs): OK[(a,c)]=set(xs)
add(1,0,[2,3]);add(1,1,[2,4]);add(1,2,[3,4,5,7])
add(2,0,[1,2,6]);add(2,1,[2,3,6,7,9]);add(2,2,[3,4,5,6,7,8,10,11]);add(2,3,[4,5,6,8,9,11,12,13])
add(3,0,[1,2,3,4,5,6,7,12,13,15]);add(3,1,[2,3,4,5,6,7,8,13,14,16,17]);add(3,2,[3,4,5,6,7,8,9,10,14,15,17,18,19]);add(3,3,[4,5,6,7,8,9,10,11,15,16,18,19,20,21]);add(3,4,[5,6,7,8,9,10,11,12,13,16,17,19,20,21,22,23])
for c in range(5): add(4,c,range(c+1,8))
def solve(m,l,d,inner,s=None,v=None,tl=30,workers=2,lmax=4,amax=4,seed=0,small=False):
    par,dep=tree(m,l);n=len(par);h=lambda y:m-dep[y]
    def under(y):
        while h(y)<3: y=par[y]
        return y
    free=[y for y in range(n) if h(y)>3 or under(y) in inner]; fs=set(free)
    dc={}
    def ds(a,b):
        if (a,b) not in dc: dc[(a,b)]=dist(par,dep,a,b)
        return dc[(a,b)]
    M=cp_model.CpModel();inn={y:[] for y in free};cover={y:[] for y in range(n)};rec=[];w={y:[] for y in free}
    for y in free:
        if y==s: continue
        for u in free:
            if u==y: continue
            b=M.NewBoolVar('');k=ds(y,u);w[y].append((b,k));inn[u].append((b,k));cover[y].append(b);rec.append((b,('v',y,u)))
        b=M.NewBoolVar('');w[y].append((b,d+dep[y]));cover[y].append(b);rec.append((b,('v',y,-1)))
    kids=lambda y:[2*y+1,2*y+2] if 0<=y<2**m-1 else []
    def sub(y):
        o=[y];i=0
        while i<len(o): o+=kids(o[i]);i+=1
        return o
    for y in range(2**(m+1)-1):
        a=h(y)
        if a<1 or a>amax or (a==m and l==0): continue
        if a<3 and not(small and y in fs): continue
        S=sub(y)
        if s in S: continue
        ch=[];x=y
        for c in range(lmax+1):
            if c:
                x=par[x]
                if x<0 or x==s: break
                ch.append(x)
            if (a,c) not in OK: break
            allv=S+ch;av=set(allv)
            for u in free+[-1]:
                if u in av: continue
                dl=d+dep[y] if u<0 else ds(y,u)
                if dl not in OK[(a,c)]: continue
                if u>=0 and ds(u,x)+c!=dl: continue
                b=M.NewBoolVar('');rec.append((b,('p',y,a,c,u)))
                if u>=0: inn[u].append((b,len(allv)))
                for z in allv: cover[z].append(b)
    for y in range(n):
        if y==s: continue
        if y in fs or h(y)==3 : M.AddExactlyOne(cover[y])
    for y in free:
        if y==s: M.Add(sum(k*b for b,k in inn[y])==v)
        else: M.Add(sum(k*b for b,k in inn[y])==sum((k-1)*b for b,k in w[y]))
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=tl;S.parameters.num_workers=workers;S.parameters.random_seed=seed
    c=S.Solve(M)
    if c in(cp_model.OPTIMAL,cp_model.FEASIBLE): return [x for b,x in rec if S.Value(b)]
    return False if c==cp_model.INFEASIBLE else None
def tryall(m,l,d,s=None,v=None,tl=20):
    """increase number of open blocks"""
    B=[y for y in range(2**(m-3)-1,2**(m-2)-1)]
    for t in range(6):
        k=[1,2,2,3,3,4][t]
        if k>len(B): k=len(B)
        In=set(random.sample(B,k)) if t else {B[0]}
        r=solve(m,l,d,In,s,v,tl=tl,small=(t%2==0),seed=t)
        if r: return r,t
    return None,None
if __name__=="__main__":
    a=sys.argv;m=int(a[1])
    for d in range(int(a[2]),int(a[3])):
        out=[]
        for l in range(0,d,int(a[4]) if len(a)>4 else 1):
            t=time.time();x,k=tryall(m,l,d,tl=8);out.append(f"{l}:"+('+%d'%k if x else '?')+','+str(round(time.time()-t)))
            print(m,d,out[-1],flush=True)
