# independent referee code for the Latin tableau partial result
import random, itertools, sys, time
from collections import Counter, defaultdict
def runs(d):
    out=[]
    for x in d:
        if out and out[-1][0]-x<=1: out[-1].append(x)
        else: out.append([x])
    return out
def color(edges,n):
    """equitable proper edge colouring of bipartite multigraph, edges list of (u,v)"""
    at=defaultdict(dict); col=[None]*len(edges)
    ends=[(('L',u),('R',v)) for u,v in edges]
    def put(e,c):
        col[e]=c
        for x in ends[e]:
            assert c not in at[x]; at[x][c]=e
    def comp(x,c,d):   # alternating walk from x starting with colour c (x misses d)
        P=[]; 
        while c in at[x]:
            e=at[x][c]; P.append(e); a,b=ends[e]; x=b if x==a else a; c,d=d,c
        return P
    def swap(P,c,d):
        for e in P:
            for x in ends[e]: del at[x][col[e]]
        for e in P: put(e,d if col[e]==c else c)
    for e,(x,y) in enumerate(ends):
        c=next(k for k in range(n) if k not in at[x]); d=next(k for k in range(n) if k not in at[y])
        if c!=d and c in at[y]: swap(comp(y,c,d),c,d)
        put(e,c)
    while 1:
        s=Counter({k:0 for k in range(n)}); s.update(col)
        hi=max(s,key=s.get); lo=min(s,key=s.get)
        if s[hi]-s[lo]<=1: return col
        for x in list(at):
            if hi in at[x] and lo not in at[x]:
                P=comp(x,hi,lo)
                if len(P)%2: swap(P,hi,lo); break
        else: raise Exception
def balanced(edges,n):
    cu=Counter();cv=Counter();E=[]
    for u,v in edges:
        E.append(((u,cu[u]//n),(v,cv[v]//n))); cu[u]+=1; cv[v]+=1
    return color(E,n)
def Sflow(edges,k):
    from ortools.graph.python import max_flow
    U=sorted({u for u,_ in edges});V=sorted({v for _,v in edges}); f=max_flow.SimpleMaxFlow()
    for i,u in enumerate(U): f.add_arc_with_capacity(0,2+i,k)
    for j,v in enumerate(V): f.add_arc_with_capacity(2+len(U)+j,1,k)
    for u,v in edges: f.add_arc_with_capacity(2+U.index(u),2+len(U)+V.index(v),1)
    f.solve(0,1); A=[e for t,e in enumerate(edges) if f.flow(len(U)+len(V)+t)]
    return f.optimal_flow(),A
def cdsflow(edges):
    D=max(max(Counter(u for u,_ in edges).values()),max(Counter(v for _,v in edges).values()))
    S=[0]+[Sflow(edges,k)[0] for k in range(1,D+1)]
    return [S[i+1]-S[i] for i in range(D)]
def cdsY(l):   # corner formula
    D=max(l[0],len(l)); cand=[(i+j,sum(max(0,x-j) for x in l[i:])) for i in range(len(l)+1) for j in range(l[0]+1)]
    b={}
    for d,u in cand: b[d]=min(u,b.get(d,u))
    S=[min(k*d+u for d,u in b.items()) for k in range(D+1)]
    return [S[i+1]-S[i] for i in range(D)]
def thm(edges,d,a):
    """follow the proof for this a; return colour class sizes; asserts |F|=S_a"""
    D=len(d); c0=color(edges,D); deg=Counter()
    for u,v in edges: deg['L',u]+=1; deg['R',v]+=1
    F={e for e,c in zip(edges,c0) if c<a}; Sa=sum(d[:a]); M=set(Sflow(edges,a)[1]) if a else set()
    assert len(M)==Sa
    while len(F)<Sa:
        A,B=F-M,M-F; inc=defaultdict(lambda:([],[]))
        for t,X in enumerate((A,B)):
            for e in X:
                for x in (('L',e[0]),('R',e[1])): inc[x][t].append(e)
        mate={}
        for x,(p,q) in inc.items():
            random.shuffle(p);random.shuffle(q)
            for e,f in zip(p,q): mate[x,e]=f; mate[x,f]=e
        done=False
        for x,(p,q) in inc.items():
            for e in q:
                if (x,e) in mate: continue
                T=[e];y=x
                while 1:
                    L,R=('L',T[-1][0]),('R',T[-1][1]); y=R if y==L else L
                    if (y,T[-1]) not in mate: break
                    T.append(mate[y,T[-1]])
                if T[-1] in B:
                    assert y!=x; F^=set(T); done=True;break
            if done:break
        assert done
        g=Counter()
        for u,v in F: g['L',u]+=1; g['R',v]+=1
        assert all(deg[x]-(D-a)<=g[x]<=a for x in deg)
    G=[e for e in edges if e not in F]
    s=[]
    if a: s+=[Counter(color(sorted(F),a))[c] for c in range(a)]
    else: assert not F
    if D-a: s+=[Counter(color(G,D-a))[c] for c in range(D-a)]
    else: assert not G
    return sorted(s,reverse=True)
def solve(r,w,d):
    from ortools.sat.python import cp_model
    p=len(r); R=runs(d); m=cp_model.CpModel(); K=[(i,j) for i in range(p) for j in range(p) if i+j<p]
    Y=[{k:m.new_int_var(0,r[k[0]]*w[k[1]],'') for k in K} for _ in R]
    for k in K: m.add(sum(y[k] for y in Y)==r[k[0]]*w[k[1]])
    for y,q in zip(Y,R):
        m.add(sum(y.values())==sum(q)); n=len(q)
        for i in range(p):
            m.add(sum(y[k] for k in K if k[0]==i)<=n*r[i]); m.add(sum(y[k] for k in K if k[1]==i)<=n*w[i])
    s=cp_model.CpSolver(); s.parameters.num_workers=1; s.parameters.max_time_in_seconds=120
    st=s.solve(m)
    if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE): return s.status_name(st)
    return [{k:s.value(v) for k,v in y.items()} for y in Y]
def shape(r,w):
    return [sum(w[:len(w)-i]) for i in range(len(r)) for _ in range(r[i])]
def build(r,w,d,Y):
    """Prop 2 sufficiency: explicit tableau, fully checked"""
    X=[]
    for y,q in zip(Y,runs(d)):
        E=[k for k,t in y.items() for _ in range(t)]; c=balanced(E,len(q))
        X+=[Counter(e for e,z in zip(E,c) if z==t) for t in range(len(q))]
    p=len(r); E3=defaultdict(list); base=0
    for i in range(p):
        E=[(c,j) for c,x in enumerate(X) for (a,j),t in x.items() if a==i for _ in range(t)]
        for (c,j),z in zip(E,balanced(E,r[i])): E3[j].append((c,base+z))
        base+=r[i]
    T={};off=0
    for j in range(p):
        for (c,row),z in zip(E3[j],color(E3[j],w[j])): assert (row,off+z) not in T; T[row,off+z]=c
        off+=w[j]
    l=shape(r,w); assert set(T)=={(i,j) for i,x in enumerate(l) for j in range(x)}
    assert len({(i,c) for (i,j),c in T.items()})==len(T)==len({(j,c) for (i,j),c in T.items()})
    cnt=Counter(T.values()); assert sorted(cnt.values(),reverse=True)==[x for x in d if x]
mode=sys.argv[1]; random.seed(12345)
if mode=='cover':
    for n in range(5,10):
        t=c=0
        for l in itertools.combinations_with_replacement(range(n,-1,-1),n):
            l=[x for x in l if x]
            if not l: continue
            d=cdsY(l); t+=1; D=len(d)
            assert all(x>=y for x,y in zip(d,d[1:])) and d[-1]>0
            c+=any((a==0 or d[0]-d[a-1]<=1) and (a==D or d[a]-d[-1]<=1) for a in range(D+1))
        print(n,c,t,flush=True)
if mode=='graphs':
    C=Counter();t0=time.time()
    while time.time()-t0<300:
        if random.random()<.3:
            l=sorted((random.randint(1,9) for _ in range(random.randint(1,9))),reverse=True); E=[(i,j) for i,x in enumerate(l) for j in range(x)]; kind='young'
            assert cdsflow(E)==cdsY(l)
        else:
            a,b=random.randint(1,9),random.randint(1,9);q=random.random(); E=[(i,j) for i in range(a) for j in range(b) if random.random()<q]; kind='rand'
        if not E: continue
        d=cdsflow(E); assert all(x>=y for x,y in zip(d,d[1:])); D=len(d)
        for a in range(D+1):
            s=thm(E,d,a); C[kind,'F reaches S_a']+=1
            if (a==0 or d[0]-d[a-1]<=1) and (a==D or d[a]-d[-1]<=1): assert s==d; C[kind,'thm ok']+=1
    print(C)
if mode=='ex':
    k=int(sys.argv[2]);K=int(sys.argv[3]);C=Counter()
    for n,x in enumerate(itertools.product(range(1,8),repeat=6)):
        r,w=x[:3],x[3:]
        if n%K!=k or r>w: continue
        d=cdsY(shape(r,w)); C['all']+=1
        if len(runs(d))<=2: C['thm']+=1; continue
        Y=solve(r,w,d)
        if isinstance(Y,str): print('BAD',r,w,d,Y,flush=True);C[Y]+=1;continue
        C['solved']+=1
        if random.random()<.1: build(r,w,d,Y); C['built']+=1
    print(C)
if mode=='rand':
    r,w=[1,4,1,12],[12,2,4,1]; d=cdsY(shape(r,w)); print(d); build(r,w,d,solve(r,w,d)); print('highs instance built')
    C=Counter();t0=time.time(); random.seed(int(sys.argv[2]))
    while time.time()-t0<600:
        p=random.randint(4,8);M=random.choice([1,2,4,8,12] if p>5 else [2,5,12,25])
        r=[random.randint(1,random.choice([1,M])) for _ in range(p)];w=[random.randint(1,random.choice([1,M])) for _ in range(p)]
        d=cdsY(shape(r,w)); g=len(runs(d))
        if g<=2: C['thm']+=1;continue
        Y=solve(r,w,d)
        if isinstance(Y,str): print('BAD',r,w,d,Y,flush=True);C[Y]+=1;continue
        C[p,'solved']+=1
        if sum(shape(r,w))<900 and random.random()<.1: build(r,w,d,Y);C['built']+=1
    print(C)
