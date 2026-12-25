# strong sl2-actions on twisted invariants of tensor products of chains; test SCD by SAT
import sys,random,time,itertools
from pysat.solvers import Cadical153
P=2**31-1
def root(m):
    # element of order m mod p  (m | p-1 = 2*3^2*7*11*31*151*331)
    for g in range(2,1000):
        h=pow(g,(P-1)//m,P)
        if all(pow(h,m//q,P)!=1 for q in (2,3,7) if m%q==0): return h
def scd(nv,rank,edges):
    """rank list symmetric about 0 step 2; edges (lo,hi). returns True/False"""
    cnt=[0];
    def new(): cnt[0]+=1; return cnt[0]
    s=Cadical153()
    col=[{k:new() for k in range(abs(r),max(rank)+1,2)} for r in rank]
    up=[[] for _ in range(nv)];dn=[[] for _ in range(nv)]
    def amo(l):
        if len(l)<=6:
            for a,b in itertools.combinations(l,2): s.add_clause([-a,-b])
        else:
            y=new(); amo(l[:4]+[y]); amo(l[4:]+[-y])
    for a,b in edges:
        e=new(); up[a].append(e); dn[b].append(e)
        for k in set(col[a])|set(col[b]):
            ca=col[a].get(k); cb=col[b].get(k)
            if ca and cb: s.add_clause([-e,-ca,cb]); s.add_clause([-e,ca,-cb])
            elif ca: s.add_clause([-e,-ca])
            else: s.add_clause([-e,-cb])
    for v in range(nv):
        c=list(col[v].values()); s.add_clause(c); amo(c); amo(up[v]); amo(dn[v])
        for k,x in col[v].items():
            if rank[v]<k: s.add_clause([-x]+up[v])
            else:
                for e in up[v]: s.add_clause([-x,-e])
            if rank[v]>-k: s.add_clause([-x]+dn[v])
            else:
                for e in dn[v]: s.add_clause([-x,-e])
    r=s.solve(); s.delete(); return r
def build(dims,gens,m,z):
    """dims: chain sizes-1; gens: list of (perm, exponent)"""
    n=len(dims); pts=list(itertools.product(*[range(d+1) for d in dims])); idx={x:i for i,x in enumerate(pts)}
    N=len(pts); orb=[-1]*N; pot=[0]*N; good=[]; reps=[]
    for i in range(N):
        if orb[i]>=0: continue
        o=len(good); orb[i]=o; st=[i]; g=True
        while st:
            a=st.pop(); x=pts[a]
            for p,e in gens:
                b=idx[tuple(x[p[j]] for j in range(n))]
                if orb[b]<0: orb[b]=o; pot[b]=(pot[a]+e)%m; st.append(b)
                elif (pot[b]-pot[a]-e)%m: g=False
        good.append(g); reps.append(i)
    nid={}; rank=[]
    for o,g in enumerate(good):
        if g: nid[o]=len(rank); rank.append(2*sum(pts[reps[o]])-sum(dims))
    edges=[]
    for o,g in enumerate(good):
        if not g: continue
        x=pts[reps[o]]; c={}
        for j in range(n):
            if x[j]>0:
                y=x[:j]+(x[j]-1,)+x[j+1:]; b=idx[y]
                if good[orb[b]]:
                    # E on L(d): v_i -> (i+1) v_{i+1}: 
                    c[orb[b]]=(c.get(orb[b],0)+x[j]*z[pot[b]])%P
        for q,w in c.items():
            if w: edges.append((nid[q],nid[o]))
    return rank,edges
if __name__=="__main__":
    seed=int(sys.argv[1]);T=float(sys.argv[2]);maxN=int(sys.argv[3]); random.seed(seed)
    t0=time.time();tot=0;bad=0;seen=set();sizes=[]
    while time.time()-t0<T:
        m=random.choice([1,2,2,2,3,6]); w=root(m) if m>1 else 1; z=[pow(w,i,P) for i in range(m)]
        n=random.randint(3,11); 
        kinds=random.choice([[1],[1],[2],[1,2],[3],[1,3],[2,3],[1,1,2],[4],[5]])
        dims=sorted(random.choice(kinds) for _ in range(n))
        N=1
        for d in dims:N*=d+1
        if N>maxN: continue
        gens=[]
        for _ in range(random.randint(1,3)):
            # random permutation in Young subgroup, often sparse
            p=list(range(n))
            for d in set(dims):
                I=[i for i in range(n) if dims[i]==d]
                if random.random()<.5: J=random.sample(I,min(len(I),random.randint(2,5)))
                else: J=I
                K=J[:]; random.shuffle(K)
                for a,b in zip(J,K): p[a]=b
            gens.append((p,random.randrange(m)))
        rank,edges=build(dims,gens,m,z)
        if not rank: continue
        key=(tuple(sorted(rank)),len(edges),tuple(sorted(edges)))
        h=hash(key)
        if h in seen: continue
        seen.add(h); tot+=1; sizes.append(len(rank))
        if len(rank)>400: continue
        if not scd(len(rank),rank,edges):
            bad+=1; print("NOSCD",len(rank),dims,gens,m,flush=True)
    print("tested",tot,"bad",bad,"median size",sorted(sizes)[len(sizes)//2] if sizes else None)
