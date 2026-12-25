# random search for (K_a,K_b)-co-critical graphs with a vertex of degree d < r-2
import sys,random,time,itertools
from pysat.solvers import Solver
a,b,r,n,d,T,seed=map(int,sys.argv[1:8]); random.seed(seed)
def arrows(n,adj,extra=None):
    # returns coloring or None. vars: red
    id={};c=0
    for i in range(n):
        for j in range(i+1,n):
            if adj[i]>>j&1: c+=1;id[i,j]=c
    s=Solver(name='cadical153')
    def cl(k,cur,cand,sg):
        if len(cur)==k:
            s.add_clause([sg*id[x,y] for x,y in itertools.combinations(cur,2)]);return
        while cand:
            l=cand&-cand;i=l.bit_length()-1;cand^=l
            cl(k,cur+[i],cand&adj[i],sg)
    cl(a,[],(1<<n)-1,-1);cl(b,[],(1<<n)-1,1)
    ok=s.solve();m=s.get_model() if ok else None;s.delete()
    if not ok:return None
    m=set(x for x in m if x>0)
    return {e:(k in m) for e,k in id.items()}
def extend(n,adj,col,u,v):
    # quick: can edge uv be added to coloring?
    for red in (1,0):
        k=(a if red else b)-2
        nb=lambda x:[y for y in range(n) if adj[x]>>y&1 and col[min(x,y),max(x,y)]==bool(red)]
        S=set(nb(u))&set(nb(v))
        bad=any(all((p<q and adj[p]>>q&1 and col[p,q]==bool(red)) for p,q in itertools.combinations(X,2)) for X in itertools.combinations(sorted(S),k))
        if not bad:return red
    return None
t0=time.time();best=99;tries=0;hist={}
while time.time()-t0<T:
    tries+=1
    while 1:
        adj=[0]*n
        def add(i,j):adj[i]|=1<<j;adj[j]|=1<<i
        for j in range(1,d+1):add(0,j)
        p=random.choice([.6,.7,.8])
        for i in range(1,n):
            for j in range(i+1,n):
                if random.random()<p:add(i,j)
        col=arrows(n,adj)
        if col:break
    non=[(i,j) for i in range(1,n) for j in range(i+1,n) if not adj[i]>>j&1];random.shuffle(non)
    if random.random()<.5: non.sort(key=lambda e:-(e[0]<=d)-(e[1]<=d))
    for i,j in non:
        q=extend(n,adj,col,i,j)
        if q is not None:
            add(i,j);col[i,j]=bool(q);continue
        add(i,j);c2=arrows(n,adj)
        if c2:col=c2
        else:adj[i]^=1<<j;adj[j]^=1<<i
    good=0
    for w in range(d+1,n):
        if extend(n,adj,col,0,w) is not None:good+=1;continue
        add(0,w)
        if arrows(n,adj):good+=1
        adj[0]^=1<<w;adj[w]^=1
    hist[good]=hist.get(good,0)+1
    if good==0:
        print("COCRITICAL n",n,"d",d,"mindeg",min(bin(x).count('1') for x in adj),adj,flush=True);
        if d<r-2:break
print(a,b,"n",n,"d",d,"tries",tries,"addable-hist",sorted(hist.items()),flush=True)
