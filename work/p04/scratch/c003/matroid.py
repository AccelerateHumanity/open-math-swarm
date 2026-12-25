# coefficient test: N on S+{e,f}, r(S)=r; count ordered pairs (A, S\A) both independent
# D = #[A spans e,f ; B spans neither] - #[A spans e not f; B spans f not e].  conjecture (strong form) D>=0
import random,sys,itertools,time
def masks(k): return range(1<<k)
def test(ind,k):  # ind[mask] for elements 0..k-1 plus e=k,f=k+1 ; all pairs from arbitrary ground set handled by caller
    E=1<<k;F=2<<k;full=E-1
    c={}
    for A in range(1<<k):
        if ind[A]: c[A]=(0 if ind[A|E] else 1)|(0 if ind[A|F] else 2)
    D=0;Q=0
    for A,x in c.items():
        y=c.get(full^A)
        if y is None: continue
        if x==3 and y==0: D+=1
        if x==1 and y==2: D-=1;Q+=1
    return D,Q
def from_vectors(vs,p):
    n=len(vs); ind=bytearray(1<<n); ind[0]=1
    # incremental echelon bases
    ech={0:()}
    for m in range(1,1<<n):
        h=m.bit_length()-1; r=m^(1<<h)
        if not ind[r]: continue
        v=list(vs[h])
        for (pv,b) in ech[r]:
            if v[pv]:
                q=v[pv]; v=[(x-q*y)%p for x,y in zip(v,b)]
        pv=next((i for i,x in enumerate(v) if x),None)
        if pv is None: continue
        iv=pow(v[pv],-1,p); ech[m]=ech[r]+((pv,tuple(x*iv%p for x in v)),); ind[m]=1
    return ind
def truncate(ind,n,r):
    return bytearray(1 if ind[m] and m.bit_count()<=r else 0 for m in range(1<<n))
def paving(n,r,rng):
    # random paving matroid: hyperplane blocks sizes>=r, pairwise meets <= r-2
    H=[]
    sizes=[s for s in range(r,n) ]
    for _ in range(400):
        s=min(n-1,r+int(rng.expovariate(rng.choice([.5,1,3]))))
        h=sum(1<<i for i in rng.sample(range(n),s))
        if all((h&g).bit_count()<=r-2 for g in H): H.append(h)
    ind=bytearray(1<<n)
    for m in range(1<<n):
        c=m.bit_count()
        if c<r or (c==r and not any(m&h==m for h in H)): ind[m]=1
    return ind
def permtest(ind,n,name,out):
    for e,f in itertools.combinations(range(n),2):
        rest=[i for i in range(n) if i not in(e,f)]; order=rest+[e,f]
        if order==list(range(n)): J=ind
        else:
            mp=[0]*(1<<n)
            for m in range(1,1<<n):
                l=m&-m; mp[m]=mp[m^l]|(1<<order[l.bit_length()-1])
            J=bytearray(ind[x] for x in mp)
        D,Q=test(J,n-2)
        if Q:
            out.append(((D+Q)/Q,D,Q,name))
            if D<0: print('COUNTEREXAMPLE',name,e,f,D,Q,n,flush=True)
rng=random.Random(int(sys.argv[2])); t0=time.time(); out=[]; cnt=0
while time.time()-t0<float(sys.argv[1]):
    n=rng.choice([6,7,8,8,9,9,10]); r=rng.randint(max(2,(n-2+1)//2),max(2,min(n-2,(n-2+1)//2+1)))
    ty=rng.randint(0,3)
    if ty==0: ind=paving(n,r,rng); nm=('pav',n,r)
    else:
        p=rng.choice([2,3,5]); d=r+(ty==2)
        vs=[]
        while len(vs)<n:
            v=[rng.randrange(p) if rng.random()<rng.choice([.4,.7]) else 0 for _ in range(d)]
            if vs and rng.random()<.15: v=list(rng.choice(vs))
            if any(v): vs.append(v)
        ind=from_vectors(vs,p); nm=('vec',p,tuple(map(tuple,vs)))
        if ty==2: ind=truncate(ind,n,r); nm=('trunc',r)+nm
    cnt+=1; permtest(ind,n,nm,out)
    if len(out)>5000: out=sorted(set(out),key=lambda x:x[0])[:30]
print('matroids',cnt)
for o in sorted(set(out),key=lambda x:x[0])[:12]: print(o)
