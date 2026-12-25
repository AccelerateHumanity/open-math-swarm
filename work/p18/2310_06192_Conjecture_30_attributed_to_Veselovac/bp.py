# Block-level search: T_3 blocks are closed (whole piece) or opened at one inner target s, using exact tables table3.txt.
import sys,time,random
from ortools.sat.python import cp_model
from cp import tree,dist,check
C={};T={}
for L in open('table3.txt'):
    q=L.split()
    if q[0]=='C': C[(3,int(q[1]))]={d for d in range(1,39) if int(q[2])>>d&1}
    else: T.setdefault((int(q[1]),int(q[2])),{})[int(q[3])]={d for d in range(0,39) if int(q[4])>>d&1}
def setP(a,c,xs): C[(a,c)]=set(xs)
def solve(m,l,d,types,s0=None,v0=None,tl=30,workers=2,lmax=3,amax=9,seed=0,single=True):
    """types: dict block -> list of allowed inner positions (0,1,3,7). s0: (block,pos) special target that keeps v0 cups"""
    par,dep=tree(m,l);n=len(par);h=lambda y:m-dep[y]
    dc={}
    def ds(a,b):
        if (a,b) not in dc: dc[(a,b)]=dist(par,dep,a,b)
        return dc[(a,b)]
    def desc(B,p): # node of T_m corresponding to heap index p in subtree at B
        path=[]
        while p: path.append(p%2==1); p=(p-1)//2
        for left in reversed(path): B=2*B+1 if left else 2*B+2
        return B
    blocks=list(range(2**(m-3)-1,2**(m-2)-1));conn=list(range(0,2**(m-3)-1))+list(range(2**(m+1)-1,n))
    st=[(B,p,desc(B,p)) for B in types for p in types[B]]
    tg=[t for _,_,t in st]+conn
    M=cp_model.CpModel();inn={t:[] for t in tg};act={t:[] for t in tg};cover={y:[] for y in blocks+conn};rec=[];jump={t:[] for t in tg}
    below=lambda u,y: dep[u]>=dep[y] and ds(u,y)==dep[u]-dep[y]
    def dests(root,c,ok):
        ch=[];x=root
        for i in range(c):
            x=par[x]; ch.append(x)
        for u in tg+[-1]:
            if u>=0 and (u in ch or below(u,root)): continue
            dl=d+dep[root] if u<0 else ds(root,u)
            if dl in ok and (u<0 or ds(u,x)+c==dl): yield u
    def chain(y,c):
        ch=[]
        for i in range(c):
            y=par[y]
            if y<0: return None
            ch.append(y)
        return ch
    for t in tg:
        if s0 and t==desc(*s0): continue
        for u in tg+[-1]:
            if u==t: continue
            k=d+dep[t] if u<0 else ds(t,u)
            b=M.NewBoolVar('');jump[t].append((b,k));rec.append((b,('j',t,u)))
            if u>=0: inn[u].append((b,k))
    for y in range(2**(m-2)-1):
        a=h(y)
        if a>amax or (a==m and l==0 and False): continue
        for c in range(lmax+1):
            if (a,c) not in C: break
            ch=chain(y,c)
            if ch is None: break
            cov=[B for B in blocks if below(B,y)]+[z for z in conn if below(z,y)]+ch
            for u in dests(y,c,C[(a,c)]):
                b=M.NewBoolVar('');rec.append((b,('p',y,a,c,u)))
                if u>=0: inn[u].append((b,2**(a+1)-1+c))
                for z in cov: cover[z].append(b)
    for B,p,t in st:
        for c in range(3):
            ch=chain(B,c)
            if ch is None: break
            for v,ok in T[(c,p)].items():
                if v==14+c: D=[None]
                else: D=list(dests(B,c,ok))
                for u in D:
                    b=M.NewBoolVar('');rec.append((b,('s',B,p,c,v,u)));act[t].append(b)
                    if v: inn[t].append((b,v))
                    if u is not None and u>=0: inn[u].append((b,14+c-v))
                    for z in [B]+ch: cover[z].append(b)
    for z in conn:
        b=M.NewBoolVar('');act[z].append(b);cover[z].append(b)
    for z in cover: M.AddExactlyOne(cover[z])
    for t in tg:
        A=sum(act[t]) if act[t] else 0
        if s0 and t==desc(*s0):
            M.Add(A==1);M.Add(sum(k*b for b,k in inn[t])==v0);continue
        M.Add(sum(b for b,_ in jump[t])==A)
        M.Add(sum(k*b for b,k in inn[t])+A==sum(k*b for b,k in jump[t]))
    S=cp_model.CpSolver();S.parameters.max_time_in_seconds=tl;S.parameters.num_workers=workers;S.parameters.random_seed=seed
    c=S.Solve(M)
    if c in(cp_model.OPTIMAL,cp_model.FEASIBLE): return [x for b,x in rec if S.Value(b)]
    return False if c==cp_model.INFEASIBLE else None
def auto(m,l,d,s0=None,v0=None,tl=15,tries=4,q=None):
    B=list(range(2**(m-3)-1,2**(m-2)-1));N=2**(m+1)-1+l
    p=q or max(1,min(len(B),N//d))
    for i in range(tries):
        k=min(len(B),p+(i+1)//2)
        S=random.sample(B,k);ty={b:random.sample([7,3,1,0],2) if i%2==0 else [7,3,1,0] for b in S}
        if s0: ty[s0[0]]=[s0[1]]
        r=solve(m,l,d,ty,s0,v0,tl=tl,seed=i)
        if r: return r
    return None
if __name__=="__main__":
    a=sys.argv;m=int(a[1])
    for c in range(8): setP(4,c,range(c+1,9 if c==0 else 8 if c<3 else c+8 if False else 8))
    if m==4: 
        for c in range(8): C.pop((4,c),None)
    if m==5: 
        for c in range(8): setP(5,c,[])
    for d in range(int(a[2]),int(a[3])):
        out=[]
        for l in range(0,d,int(a[4]) if len(a)>4 else 1):
            t=time.time();x=auto(m,l,d);out.append(f"{l}"+('+' if x else '?')+str(round(time.time()-t)))
        print(m,d,*out,flush=True)
